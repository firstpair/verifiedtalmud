import VerifiedTalmud.Catalog
/-! 36b:9–10. Restrict the comparison to the conduct discussed. The reply limits the Sinai tradition to the public case. Assume the same private case is already covered. This models the objection and leaves later distinctions open. -/
namespace Talmud.SinaiAndTheEarlierPrivateDecree
open Catalog

def paragraph9 : List String := ["ישראל", "הבא", "על", "העובדת", "כוכבים", "הלכה", "למשה", "מסיני", "היא", "דאמר", "מר", "הבועל", "ארמית", "קנאין", "פוגעין", "בו"]
def paragraph10 : List String := ["א\"ל", "דאורייתא", "בפרהסיא", "וכמעשה", "שהיה", "ואתו", "אינהו", "גזור", "אפילו", "בצינעא", "בצינעא", "נמי", "בית", "דינו", "של", "חשמונאי", "גזרו"]

def words : List String := paragraph9 ++ paragraph10
abbrev transmitter := «moses»
abbrev covered (publicCase earlierDecree newDecree : Bool) := publicCase || earlierDecree || newDecree

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 6).take 1 = ["למשה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 5).take 4 = ["הלכה", "למשה", "מסיני", "היא"] ∧
     (words.drop 17).take 2 = ["דאורייתא", "בפרהסיא"] ∧
     (words.drop 23).take 3 = ["גזור", "אפילו", "בצינעא"]) ∧
    (transmitter = «moses» ∧ (covered p false true ≠ covered p false false ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 26).take 7 = ["בצינעא", "נמי", "בית", "דינו", "של", "חשמונאי", "גזרו"]) ∧
    (covered p true true = covered p true false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SinaiAndTheEarlierPrivateDecree
