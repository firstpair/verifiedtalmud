import VerifiedTalmud.Catalog
/-! 4a:8. The first question names Gilead and the second refers back to it with there. Both ask about absence using the same negative word. The explanation reads the verse as a missed possibility. Even granting that seeking help could have led to annulment, availability alone does not establish that help was sought. -/
namespace Talmud.JeremiahsTwoQuestionsAboutGilead
open Catalog

def words : List String := ["והיינו", "דקאמר", "להו", "נביא", "לישראל", "(ירמיהו", "ח,", "כב)", "הצרי", "אין", "בגלעד", "אם", "רופא", "אין", "שם"]

abbrev balm293 := (words.drop 8).take 3
abbrev physician293 := words.drop 11
abbrev remedy293 (sought possible : Bool) := sought = true → possible = true

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 5).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase  :
    (inPassage «jeremiah» = true ∧
     (words.drop 8).take 7 = ["הצרי", "אין", "בגלעד", "אם", "רופא", "אין", "שם"]) ∧
    (balm293 = ["הצרי","אין","בגלעד"] ∧ physician293 = ["אם","רופא","אין","שם"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «jeremiah» = true ∧
     (words.drop 0).take 5 = ["והיינו", "דקאמר", "להו", "נביא", "לישראל"] ∧
     (words.drop 11).take 4 = ["אם", "רופא", "אין", "שם"]) ∧
    (remedy293 s true ∧ (remedy293 s false ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.JeremiahsTwoQuestionsAboutGilead
