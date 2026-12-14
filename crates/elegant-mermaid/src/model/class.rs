use crate::syntax::entities::decode_entities;
use crate::{
    diag::Diagnostic,
    source::Span,
    syntax::class::{ast::*, diagnostic},
};

#[derive(Debug, Clone, Default)]
pub struct Model {
    pub declarations: Vec<Declaration>,
    pub classes: Vec<Class>,
    pub namespaces: Vec<Namespace>,
    pub relations: Vec<Relation>,
    pub notes: Vec<Note>,
    pub direction: String,
    pub acc_title: String,
    pub acc_descr: String,
    pub definitions: Vec<(String, String)>,
    pub css_references: Vec<CssReference>,
    interfaces: usize,
    note_ordinal: usize,
    taken: std::collections::BTreeSet<String>,
}
#[derive(Debug, Clone)]
pub struct Declaration {
    pub class: usize,
    pub span: Span,
}
#[derive(Debug, Clone)]
pub struct CssReference {
    pub name: String,
    pub span: Span,
}
#[derive(Debug, Clone)]
pub struct MethodCandidate {
    pub key: String,
    pub span: Span,
}
#[derive(Debug, Clone)]
pub struct Class {
    pub id: String,
    pub label: String,
    pub generic: String,
    pub span: Span,
    pub parent: String,
    pub css_classes: Vec<String>,
    pub annotations: Vec<String>,
    pub attributes: Vec<Member>,
    pub methods: Vec<Member>,
    pub method_candidates: Vec<MethodCandidate>,
    pub styles: Vec<String>,
    pub interaction: Vec<String>,
    pub interface_owner: String,
}
#[derive(Debug, Clone)]
pub struct Member {
    pub text: String,
    pub span: Span,
    pub visibility: String,
    pub is_static: bool,
    pub is_abstract: bool,
}
#[derive(Debug, Clone)]
pub struct Namespace {
    pub id: String,
    pub label: String,
    pub parent: String,
    pub explicit: bool,
}
#[derive(Debug, Clone)]
pub struct Note {
    pub id: String,
    pub target: String,
    pub text: String,
    pub parent: String,
    pub span: Span,
}
#[derive(Debug, Clone)]
pub struct Relation {
    pub from: String,
    pub to: String,
    pub span: Span,
    pub from_span: Span,
    pub to_span: Span,
    pub marker_start: String,
    pub marker_end: String,
    pub multiplicity_start: Option<String>,
    pub multiplicity_end: Option<String>,
    pub dashed: bool,
    pub label: String,
}

pub fn resolve(_source: &str, document: &Start<'_>) -> (Model, Vec<Diagnostic>) {
    let mut model = Model {
        direction: "TB".into(),
        ..Model::default()
    };
    model.reserve(&document.statements, "");
    let mut diagnostics = Vec::new();
    model.statements(&document.statements, "", &mut diagnostics);
    (model, diagnostics)
}

impl Model {
    fn generated_id(&mut self, prefix: &str, interface: bool) -> String {
        let ordinal = if interface {
            &mut self.interfaces
        } else {
            &mut self.note_ordinal
        };
        loop {
            let id = format!("{prefix}{ordinal}");
            *ordinal += 1;
            if self.taken.insert(id.clone()) {
                return id;
            }
        }
    }
    fn reserve(&mut self, statements: &[Statement<'_>], parent: &str) {
        for statement in statements {
            match statement {
                Statement::Class(class) => {
                    self.taken.insert(class.name.value.clone());
                }
                Statement::Member {
                    name,
                    member: Some(_),
                } => {
                    self.taken.insert(name.value.clone());
                }
                Statement::Relation(relation) => {
                    self.taken.insert(relation.from.value.clone());
                    self.taken.insert(relation.to.value.clone());
                }
                Statement::Namespace(namespace) => {
                    let id = if parent.is_empty() {
                        namespace.name.value.clone()
                    } else {
                        format!("{parent}.{}", namespace.name.value)
                    };
                    let mut prefix = String::new();
                    for part in id.split('.') {
                        if !prefix.is_empty() {
                            prefix.push('.');
                        }
                        prefix.push_str(part);
                        self.taken.insert(prefix.clone());
                    }
                    self.reserve(&namespace.children, &id);
                }
                _ => {}
            }
        }
    }

    fn ensure(&mut self, name: &ClassName<'_>) -> usize {
        if let Some(index) = self.classes.iter().position(|class| class.id == name.value) {
            return index;
        }
        let index = self.classes.len();
        self.classes.push(Class {
            id: name.value.clone(),
            label: decode_entities(&name.value),
            generic: name.generic.clone(),
            span: name.span,
            parent: String::new(),
            css_classes: vec!["default".into()],
            annotations: Vec::new(),
            attributes: Vec::new(),
            methods: Vec::new(),
            method_candidates: Vec::new(),
            styles: Vec::new(),
            interaction: Vec::new(),
            interface_owner: String::new(),
        });
        index
    }
    fn statements(
        &mut self,
        statements: &[Statement<'_>],
        parent: &str,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        for statement in statements {
            self.statement(statement, parent, diagnostics);
        }
    }
    fn statement(
        &mut self,
        statement: &Statement<'_>,
        parent: &str,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        match statement {
            Statement::Class(class) => self.class(class, parent),
            Statement::Namespace(namespace) => self.namespace(namespace, parent, diagnostics),
            Statement::Member {
                name,
                member: Some(member),
            } => {
                let index = self.ensure(name);
                self.classes[index].add_member(member);
            }
            Statement::Member { member: None, .. } => {}
            Statement::Relation(relation) => self.relation(relation),
            Statement::Annotation { name, annotation } => {
                self.annotation(name, annotation, diagnostics)
            }
            Statement::Note { span, target, text } => {
                self.note(*span, target.as_ref(), text, parent)
            }
            Statement::Direction(direction) => self.direction = direction.as_ref().into(),
            Statement::Accessibility { title, text } => {
                if *title {
                    self.acc_title = text.trim().into();
                } else {
                    self.acc_descr = text.trim().into();
                }
            }
            _ => self.metadata(statement),
        }
    }
    fn class(&mut self, statement: &ClassStatement<'_>, parent: &str) {
        let index = self.ensure(&statement.name);
        self.declarations.push(Declaration {
            class: index,
            span: statement.name.span,
        });
        if let Some(css) = &statement.css_class {
            self.css_references.push(CssReference {
                name: css.text.as_ref().into(),
                span: css.span,
            });
        }
        let class = &mut self.classes[index];
        if let Some(label) = &statement.label {
            class.label = decode_entities(label.as_ref());
        }
        class.parent = parent.into();
        if let Some(css) = &statement.css_class {
            class.css_classes.push(css.text.as_ref().into());
        }
        if let Some(annotation) = &statement.annotation {
            class.annotations.push(annotation.clone());
        }
        for member in &statement.members {
            class.add_member(member);
        }
    }
    fn annotation(
        &mut self,
        name: &ClassName<'_>,
        annotation: &str,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        if let Some(class) = self.classes.iter_mut().find(|class| class.id == name.value) {
            class.annotations.push(annotation.into());
        } else {
            diagnostics.push(diagnostic(
                "class/annotation-target-unknown",
                format!("annotation references unknown class {}", name.value),
                name.span,
            ));
        }
    }
    fn namespace(
        &mut self,
        statement: &NamespaceStatement<'_>,
        parent: &str,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let qualified = if parent.is_empty() {
            statement.name.value.clone()
        } else {
            format!("{parent}.{}", statement.name.value)
        };
        let mut id = String::new();
        let mut ancestor = String::new();
        for segment in qualified.split('.') {
            if !id.is_empty() {
                id.push('.');
            }
            id.push_str(segment);
            if !self.namespaces.iter().any(|namespace| namespace.id == id) {
                self.namespaces.push(Namespace {
                    id: id.clone(),
                    label: segment.into(),
                    parent: ancestor,
                    explicit: false,
                });
            }
            ancestor = id.clone();
        }
        if let Some(namespace) = self
            .namespaces
            .iter_mut()
            .find(|namespace| namespace.id == qualified)
        {
            namespace.explicit = true;
            if let Some(label) = statement.label.as_deref().filter(|s| !s.is_empty()) {
                namespace.label = decode_entities(label);
            }
        }
        self.statements(&statement.children, &qualified, diagnostics);
    }
    fn note(&mut self, span: Span, target: Option<&ClassName<'_>>, text: &str, parent: &str) {
        let target = target
            .filter(|name| self.classes.iter().any(|class| class.id == name.value))
            .map_or_else(String::new, |name| name.value.clone());
        let id = self.generated_id("note", false);
        self.notes.push(Note {
            id,
            target,
            text: decode_entities(text),
            parent: parent.into(),
            span,
        });
    }
    fn relation(&mut self, relation: &RelationStatement<'_>) {
        let mut from = relation.from.clone();
        let mut to = relation.to.clone();
        if relation.marker_start == Some("lollipop") && relation.marker_end.is_none() {
            from = self.interface(&from, &to);
        }
        if relation.marker_end == Some("lollipop") && relation.marker_start.is_none() {
            to = self.interface(&to, &from);
        }
        self.ensure(&from);
        self.ensure(&to);
        self.relations.push(Relation {
            from: from.value,
            to: to.value,
            span: relation.span,
            from_span: relation.from.span,
            to_span: relation.to.span,
            marker_start: relation.marker_start.unwrap_or("none").into(),
            marker_end: relation.marker_end.unwrap_or("none").into(),
            multiplicity_start: relation
                .multiplicity_start
                .as_deref()
                .map(|s| s.trim().into()),
            multiplicity_end: relation
                .multiplicity_end
                .as_deref()
                .map(|s| s.trim().into()),
            dashed: relation.dashed,
            label: decode_entities(relation.label.as_deref().unwrap_or("").trim()),
        });
    }
    fn interface<'a>(&mut self, name: &ClassName<'a>, owner: &ClassName<'_>) -> ClassName<'a> {
        let mut interface = name.clone();
        interface.value = self.generated_id("interface", true);
        let index = self.ensure(&interface);
        self.classes[index].label = name.value.clone();
        self.classes[index].interface_owner = owner.value.clone();
        interface
    }
    fn metadata(&mut self, statement: &Statement<'_>) {
        match statement {
            Statement::Style { target, text } => {
                for class in self.classes.iter_mut().filter(|class| class.id == *target) {
                    class.styles.push(text.as_ref().into());
                }
            }
            Statement::CssClass { target, name } => {
                self.css_references.push(CssReference {
                    name: name.text.as_ref().into(),
                    span: name.span,
                });
                for class in self
                    .classes
                    .iter_mut()
                    .filter(|class| target.split(',').any(|id| id.trim() == class.id))
                {
                    class.css_classes.push(name.text.as_ref().into());
                }
            }
            Statement::ClassDef { targets, text } => {
                for target in targets {
                    self.definitions
                        .push((target.clone(), text.as_ref().into()));
                    for class in self
                        .classes
                        .iter_mut()
                        .filter(|class| class.css_classes.iter().any(|name| name.contains(target)))
                    {
                        class.styles.push(text.as_ref().into());
                    }
                }
            }
            Statement::Click { target, values } => {
                for class in self.classes.iter_mut().filter(|class| class.id == *target) {
                    class
                        .interaction
                        .extend(values.iter().map(|value| value.as_ref().into()));
                }
            }
            _ => {}
        }
    }
}

impl Class {
    fn add_member(&mut self, member: &MemberStatement<'_>) {
        if member.text.contains('(') {
            self.method_candidates.push(MethodCandidate {
                key: member.text.split_whitespace().collect::<Vec<_>>().join(" "),
                span: member.span,
            });
        }
        let text = member.text.trim();
        if text.is_empty() {
            return;
        }
        if let Some(annotation) = text
            .strip_prefix("<<")
            .and_then(|text| text.strip_suffix(">>"))
        {
            self.annotations.push(annotation.into());
            return;
        }
        let parsed = Member::parse(text, member.span);
        if text.find(')').is_some_and(|index| index > 0) {
            self.methods.push(parsed);
        } else {
            self.attributes.push(parsed);
        }
    }
    pub fn rows(&self) -> Vec<Vec<String>> {
        let mut heading = Vec::new();
        for annotation in &self.annotations {
            heading.extend(format!("«{annotation}»").split('\n').map(String::from));
        }
        let name = if self.generic.is_empty() {
            self.label.clone()
        } else {
            format!("{}<{}>", self.label, self.generic)
        };
        heading.extend(name.split('\n').map(String::from));
        vec![
            heading,
            self.attributes
                .iter()
                .flat_map(|member| member.text.split('\n').map(String::from))
                .collect(),
            self.methods
                .iter()
                .flat_map(|member| member.text.split('\n').map(String::from))
                .collect(),
        ]
    }
}

impl Member {
    fn parse(text: &str, span: Span) -> Self {
        let visibility = text
            .chars()
            .next()
            .filter(|c| matches!(c, '#' | '+' | '~' | '-'))
            .map_or_else(String::new, |c| c.to_string());
        let mut is_static = text.ends_with('$');
        let mut is_abstract = text.ends_with('*');
        let mut display = text.trim_end_matches(['$', '*']).to_owned();
        if let Some((method, classifier)) = method_display(&display) {
            is_static |= classifier == Some('$');
            is_abstract |= classifier == Some('*');
            display = method;
        }
        let mut generic = String::new();
        let mut open = false;
        for (index, character) in display.chars().enumerate() {
            if character == '~' && index != 0 {
                generic.push(if open { '>' } else { '<' });
                open = !open;
            } else {
                generic.push(character);
            }
        }
        display = decode_entities(&generic);
        Self {
            text: display,
            span,
            visibility,
            is_static,
            is_abstract,
        }
    }
}

fn method_display(text: &str) -> Option<(String, Option<char>)> {
    let close = text.rfind(')')?;
    let open = text[..close].rfind('(')?;
    let parameters = text[open + 1..close].trim();
    let suffix = &text[close + 1..];
    let classifier = suffix
        .chars()
        .next()
        .filter(|character| matches!(character, '$' | '*'));
    let returns = if classifier.is_some() {
        &suffix[1..]
    } else {
        suffix
    };
    let returns = returns.trim().trim_end_matches(['$', '*']);
    let mut display = format!("{}({parameters})", &text[..open]);
    if !returns.is_empty() {
        display.push_str(" : ");
        display.push_str(returns);
    }
    Some((display, classifier))
}

#[cfg(test)]
mod parity_tests {
    use super::*;

    #[test]
    fn generated_ids_skip_declarations() {
        let source = "classDiagram\nnote \"first\"\nclass note0\nclass note1\nclass interface0\nA --() Port\nnote \"second\"\n";
        let parsed = crate::syntax::class::parse(source, &[]);
        assert!(
            parsed.diagnostics.is_empty(),
            "class source {source:?} produced syntax diagnostics: {:?}",
            parsed.diagnostics
        );
        let (model, diagnostics) = resolve(source, &parsed.document);
        assert!(
            diagnostics.is_empty(),
            "class source {source:?} produced resolution diagnostics: {diagnostics:?}"
        );
        assert_eq!(model.notes[0].id, "note2");
        assert_eq!(model.notes[1].id, "note3");
        assert_eq!(model.classes.len(), 5);
        assert!(
            model
                .classes
                .iter()
                .any(|class| class.id == "interface1" && !class.interface_owner.is_empty()),
            "class source {source:?} must allocate an owned interface1 after declared IDs; classes: {:?}",
            model.classes
        );
    }

    #[test]
    fn package_visibility_survives_generic_conversion() {
        let member = Member::parse("~attribute **bold***", Span { start: 0, end: 19 });
        assert_eq!(member.visibility, "~");
        assert_eq!(member.text, "~attribute **bold");
    }

    #[test]
    fn multiline_heading_has_distinct_rows() {
        let source = "classDiagram\nclass A[\"First\nSecond\"]\n";
        let parsed = crate::syntax::class::parse(source, &[]);
        let (model, diagnostics) = resolve(source, &parsed.document);
        assert!(
            diagnostics.is_empty(),
            "multiline class source {source:?} produced resolution diagnostics: {diagnostics:?}"
        );
        assert_eq!(model.classes[0].rows()[0], ["First", "Second"]);
    }

    #[test]
    fn labels_decode_entities_and_keep_identities_raw() {
        let source = "classDiagram\nclass A[\"#quot;box#quot; #35;\"]\nclass A {\n+#quot;attr#quot; #35;\n+get(#35;in) #quot;out#quot;\n}\nnote for A \"#quot;note#quot; #35;\"\nnamespace Shop[\"#quot;shop#quot; #35;\"] {\nclass C\n}\n";
        let parsed = crate::syntax::class::parse(source, &[]);
        assert!(
            parsed.diagnostics.is_empty(),
            "class source {source:?} produced syntax diagnostics: {:?}",
            parsed.diagnostics
        );
        let (model, diagnostics) = resolve(source, &parsed.document);
        assert!(
            diagnostics.is_empty(),
            "class source {source:?} produced resolution diagnostics: {diagnostics:?}"
        );
        assert_eq!(model.classes[0].id, "A");
        assert_eq!(model.classes[0].label, "\"box\" #");
        assert_eq!(model.classes[0].attributes.len(), 1);
        assert_eq!(model.classes[0].attributes[0].text, "+\"attr\" #");
        assert_eq!(model.classes[0].methods.len(), 1);
        assert_eq!(model.classes[0].methods[0].text, "+get(#in) : \"out\"");
        assert_eq!(model.notes.len(), 1);
        assert_eq!(model.notes[0].text, "\"note\" #");
        assert_eq!(model.namespaces.len(), 1);
        assert_eq!(model.namespaces[0].label, "\"shop\" #");
    }
}
