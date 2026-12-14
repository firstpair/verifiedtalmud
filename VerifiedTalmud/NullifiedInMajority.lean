import VerifiedTalmud.Catalog
/-! 27b:12. A true flag is carrying and a false flag contact. Rabbi Yoḥanan explains the teaching by nullification in a majority. Let a be the lesser part and b the greater. -/
namespace Talmud.NullifiedInMajority
open Catalog

def words : List String := ["אלמא", "ולד", "מעליא", "הוא", "ואמאי", "תני", "רבי", "חייא", "אינה", "מטמאה", "לא", "במגע", "ולא", "במשא", "אמר", "רבי", "יוחנן", "משום", "בטול", "ברוב", "נגעו", "בה"]

abbrev imparts (_carrying : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 7).take 1 = ["חייא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 6 = ["אינה", "מטמאה", "לא", "במגע", "ולא", "במשא"]) ∧
    (imparts m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 5 = ["משום", "בטול", "ברוב", "נגעו", "בה"]) ∧
    (a < b → 2*a < a + b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NullifiedInMajority
