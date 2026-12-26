package main

import (
	"fmt"
	"os"

	"github.com/gosuda/elegant-mermaid/tools/randgraph/gen"
)

func main() {
	args := os.Args[1:]
	if len(args) == 0 {
		total, err := gen.ValidateAllManifests(".")
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		fmt.Printf("randmanifest: verified %d distinct inputs across %d families\n", total, len(gen.Families()))
		return
	}
	total := 0
	for _, family := range args {
		count, err := gen.ValidateFamilyManifest(".", family)
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		total += count
		fmt.Printf("randmanifest: family %s verified (%d inputs, 0000..1999)\n", family, count)
	}
	if len(args) == len(gen.Families()) && total != gen.TotalRandomCases {
		fmt.Fprintf(os.Stderr, "randmanifest: expected %d total cases, got %d\n", gen.TotalRandomCases, total)
		os.Exit(1)
	}
}
