import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 15a:12. Abaye treats the side post as a partition and Rava as a marker.
MODEL: Assume other requisites met. Distinguish side posts from ordinary partitions, varying purposeful construction.
-/
namespace Talmud.SpontaneousPostRoles
open Catalog

def test (v : Person) (p m : Prop) := (v=«abaye» ∨ v=«rava» ∧ (¬p ∨ m))

def attribution12 : List String := ["אלא", "במחיצות", "כולי", "עלמא", "לא", "פליגי", "דהויא", "מחיצה", "כי", "פליגי", "בלחי", "אביי", "לטעמיה", "דאמר", "לחי", "משום", "מחיצה", "ומחיצה", "העשויה", "מאליה", "הויא", "מחיצה", "ורבא", "לטעמיה", "דאמר", "לחי", "משום", "היכר", "אי", "עבידא", "בידים", "הויא", "היכר", "ואי", "לא", "לא", "הוי", "היכר"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution12.drop 11).take 2 = ["אביי", "לטעמיה"]) else
  false

theorem criterion (p m : Prop) :
    test «abaye» p m ∧ ¬test «rava» p m ↔ p ∧ ¬m := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (p m : Prop) :
    (participant «abaye» = true) ∧
    (¬(test «rava» p m ↔ test «rava» (¬p) m) ↔ ¬m) := by
  refine ⟨by decide, ?_⟩
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.SpontaneousPostRoles
