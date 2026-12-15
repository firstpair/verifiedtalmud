import VerifiedTalmud.Catalog
/-! 23b:13. Model the express exception where there is a dispute. Exclusion from the rule gives no contrary verdict. Compare the bare chapter restriction with the qualified formulation. The subsequent question remains open. -/
namespace Talmud.TheDisputedExceptionToRavsChapterRule
open Catalog

def words : List String := ["וכיון", "דאמר", "רב", "הלכתא", "בכוליה", "פירקין", "בר", "מפלוגתא"]

abbrev covered (inChapter disputed : Bool) := inChapter && !disputed

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["דאמר", "רב"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 3).take 5 = ["הלכתא", "בכוליה", "פירקין", "בר", "מפלוגתא"]) ∧
    (covered true d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 4).take 4 = ["בכוליה", "פירקין", "בר", "מפלוגתא"]) ∧
    (covered c d ≠ c ↔ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.TheDisputedExceptionToRavsChapterRule
