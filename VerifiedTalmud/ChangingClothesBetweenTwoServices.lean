import VerifiedTalmud.Catalog
/-! 23b:7. True in the first position denotes clothes used in cooking. Only the cited restriction on pouring is modeled. Compare the soiled garment with a fresh one. The analogy motivates distinct clothing for the two duties. -/
namespace Talmud.ChangingClothesBetweenTwoServices
open Catalog

def words : List String := ["אמר", "מר", "אחרים", "פחותין", "מהן", "כדתנא", "דבי", "רבי", "ישמעאל", "דתנא", "דבי", "רבי", "ישמעאל", "בגדים", "שבשל", "בהן", "קדרה", "לרבו", "לא", "ימזוג", "בהן", "כוס", "לרבו"]

abbrev acceptable (cooked pouring : Bool) := !(cooked && pouring)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 7).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 10 = ["בגדים", "שבשל", "בהן", "קדרה", "לרבו", "לא", "ימזוג", "בהן", "כוס", "לרבו"]) ∧
    (acceptable c true = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 2).take 3 = ["אחרים", "פחותין", "מהן"] ∧
     (words.drop 18).take 5 = ["לא", "ימזוג", "בהן", "כוס", "לרבו"]) ∧
    (acceptable true p ≠ acceptable false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ChangingClothesBetweenTwoServices
