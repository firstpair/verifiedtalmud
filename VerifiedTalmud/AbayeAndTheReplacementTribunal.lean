import VerifiedTalmud.Catalog
/-! 16a:15. Represent distinct people by distinct numbers, with the first panel imposing ostracism. Assume the restriction attributed here to Abaye for a wholly different panel. Leave partial overlap open. -/
namespace Talmud.AbayeAndTheReplacementTribunal
open Catalog

def words : List String := ["אלמא", "קסבר", "אביי", "הני", "בי", "תלתא", "דשמיתו", "לא", "אתו", "תלתא", "אחריני", "ושרו", "ליה"]

abbrev panel (start : Nat) := [start, start+1, start+2]
abbrev otherThree (xs ys : List Nat) := xs.length = 3 ∧ ys.length = 3 ∧ ∀ x ∈ xs, x ∉ ys

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 4 = ["הני", "בי", "תלתא", "דשמיתו"]) ∧
    ((panel 0).length = (panel 3).length ∧ otherThree (panel 0) (panel 3)) := by
  refine ⟨by decide, ?_⟩
  simp [otherThree, panel]

theorem consequence (release : List Nat → Prop) (h : ∀ ys, otherThree (panel 0) ys → ¬ release ys) :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 6 = ["לא", "אתו", "תלתא", "אחריני", "ושרו", "ליה"]) ∧
    (¬ release (panel 3)) := by
  refine ⟨by decide, ?_⟩
  apply h; simp [otherThree, panel]

end Talmud.AbayeAndTheReplacementTribunal
