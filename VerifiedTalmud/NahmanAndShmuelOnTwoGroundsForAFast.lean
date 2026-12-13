import VerifiedTalmud.Catalog
/-! 21b:12–13. Record the first comparison by a difference in rank and the second explanation by the stated caravan connection. Adding the latter explains a new case precisely when the first comparison fails but the connection holds. The two reported grounds can produce the same decision. No function of the decision alone recovers the first ground for every possible pair. -/
namespace Talmud.NahmanAndShmuelOnTwoGroundsForAFast
open Catalog

def paragraph12 : List String := ["אמרו", "ליה", "לרב", "נחמן", "איכא", "מותנא", "בארעא", "דישראל", "גזר", "תעניתא", "אמר", "אם", "גבירה", "לוקה", "שפחה", "לא", "כל", "שכן"]
def paragraph13 : List String := ["טעמא", "דגבירה", "ושפחה", "הא", "שפחה", "ושפחה", "לא", "והא", "אמרו", "ליה", "לשמואל", "איכא", "מותנא", "בי", "חוזאי", "גזר", "תעניתא", "שאני", "התם", "כיון", "דאיכא", "שיירתא", "דלווי", "ואתיא", "בהדיה"]

def words : List String := paragraph12 ++ paragraph13
def explained (rank caravans : Bool) := rank || caravans

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["לרב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 28).take 1 = ["לשמואל"]) else
  false

theorem textualCase (r c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 7 = ["אם", "גבירה", "לוקה", "שפחה", "לא", "כל", "שכן"] ∧
     (words.drop 21).take 4 = ["הא", "שפחה", "ושפחה", "לא"] ∧
     (words.drop 35).take 5 = ["שאני", "התם", "כיון", "דאיכא", "שיירתא"]) ∧
    (explained r c ≠ r ↔ r = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 2 = ["גזר", "תעניתא"] ∧
     (words.drop 25).take 4 = ["והא", "אמרו", "ליה", "לשמואל"] ∧
     (words.drop 33).take 4 = ["גזר", "תעניתא", "שאני", "התם"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ r c, f (explained r c) = r) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  have e := (h true false).symm.trans (h false true)
  contradiction

end Talmud.NahmanAndShmuelOnTwoGroundsForAFast
