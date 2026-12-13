import VerifiedTalmud.Catalog

namespace Talmud.ContingentGuilt
open Catalog

/- SOURCE: Keritot 22b:20–21.
MODELING: Rava’s conditional assignment under Tarfon keeps a provisional offering when uncertainty persists. Assume identical eligible species, and model the alternative assignment upon definite confirmation. -/

def provisional (p : Person) (confirmed : Prop) (sameKind : Prop) := p=rava ∧ (¬confirmed ∧ sameKind)

theorem criterion (confirmed : Prop) (sameKind : Prop) : provisional rava confirmed True ∧ ¬provisional rava confirmed sameKind ↔ ¬confirmed ∧ ¬sameKind := by
  unfold provisional at *
  grind

theorem consequence (confirmed : Prop) (sameKind : Prop) (h : sameKind) : provisional rava confirmed sameKind ↔ ¬confirmed := by
  unfold provisional at *
  grind

end Talmud.ContingentGuilt
