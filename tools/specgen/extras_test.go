package main

import (
	"encoding/json"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestSamplesJSONPrefersPinnedOverShorterEmpty(t *testing.T) {
	kinds := []string{"gantt", "wardley", "cynefin"}
	empty := map[string]string{
		"gantt":   "gantt\n",
		"wardley": "wardley-beta\ntitle Empty\n",
		"cynefin": "cynefin-beta\ncomplex\n",
	}
	usable := map[string]string{
		"gantt":   "gantt\n  Task A : a1, 2026-01-01, 1d\n",
		"wardley": "wardley-beta\ncomponent App [0.50, 0.50]\n",
		"cynefin": "cynefin-beta\ncomplex\n  \"Probe\"\n",
	}
	root := t.TempDir()
	verdicts := map[string]verdict{}
	inputs := &inputs{root: root}
	for _, kind := range kinds {
		inputs.kinds = append(inputs.kinds, kindInput{ID: kind})
		emptyPath := "corpus/" + kind + "/empty.mmd"
		verdicts[emptyPath] = verdict{Accept: true, Kind: kind}
		writeFile(t, filepath.Join(root, filepath.FromSlash(emptyPath)), empty[kind])
		pinned := preferredSamplePaths[kind]
		verdicts[pinned] = verdict{Accept: true, Kind: kind}
		writeFile(t, filepath.Join(root, filepath.FromSlash(pinned)), usable[kind])
	}
	data, err := json.Marshal(verdicts)
	require.NoError(t, err)
	writeFile(t, filepath.Join(root, "corpus", "verdicts.json"), string(data))

	out, err := samplesJSON(inputs)
	require.NoError(t, err)
	var samples []sample
	require.NoError(t, json.Unmarshal(out, &samples))
	require.Len(t, samples, len(kinds))
	for i, kind := range kinds {
		require.Equal(t, kind, samples[i].Kind)
		require.Equal(t, preferredSamplePaths[kind], samples[i].Path)
		require.Equal(t, usable[kind], samples[i].Source)
	}
}

func TestSamplesJSONFailsWithoutAcceptedPinnedSample(t *testing.T) {
	t.Run("not accepted", func(t *testing.T) {
		root := t.TempDir()
		verdicts := map[string]verdict{
			"corpus/gantt/empty.mmd": {Accept: true, Kind: "gantt"},
		}
		data, err := json.Marshal(verdicts)
		require.NoError(t, err)
		writeFile(t, filepath.Join(root, "corpus", "verdicts.json"), string(data))
		writeFile(t, filepath.Join(root, "corpus", "gantt", "empty.mmd"), "gantt\n")

		_, err = samplesJSON(&inputs{root: root, kinds: []kindInput{{ID: "gantt"}}})
		require.ErrorContains(t, err, "preferred sample for gantt: "+preferredSamplePaths["gantt"])
	})

	t.Run("verdicts missing", func(t *testing.T) {
		root := t.TempDir()
		_, err := samplesJSON(&inputs{root: root, kinds: []kindInput{{ID: "gantt"}}})
		require.ErrorContains(t, err, "preferred sample for gantt: "+preferredSamplePaths["gantt"])
	})
}
