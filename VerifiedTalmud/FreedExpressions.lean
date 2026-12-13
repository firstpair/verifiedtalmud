import VerifiedTalmud.Catalog

namespace Talmud.FreedExpressions
open Catalog

/- SOURCE: Yevamot 70b:1–3.
MODELING: Two available expressions can be assigned one per side of the analogy, avoiding a one-sided objection. Leave unqualified Elazar unidentified. -/

def freedExpressions (left : Nat) (right : Nat) := left+right=2 ∧ 0<left ∧ 0<right

theorem criterion (left : Nat) (right : Nat) : freedExpressions left right ↔ left=1 ∧ right=1 := by
  unfold freedExpressions at *
  grind

theorem consequence (left : Nat) (right : Nat) (h : left=2 ∨ right=2) : ¬freedExpressions left right := by
  unfold freedExpressions at *
  grind

/- SOURCE: Yevamot 70b:5–8.
MODELING: Rava privileges a restriction explicit in the Paschal source over one itself learned from tithes. Test derivation depth without counting other reasons. -/

def analogyDepth (p : Person) (directDepth : Nat) (extra : Nat) (common : Nat) := p=rava ∧ (directDepth+common<directDepth+extra+common)

theorem analogyDepthCase (directDepth : Nat) (extra : Nat) (common : Nat) : analogyDepth rava directDepth extra common ↔ 0<extra := by
  unfold analogyDepth at *
  grind

theorem analogyDepthResult (directDepth : Nat) (common : Nat) : analogyDepth rava directDepth 1 common ∧ ¬analogyDepth rava directDepth 0 common := by
  unfold analogyDepth at *
  grind

end Talmud.FreedExpressions
