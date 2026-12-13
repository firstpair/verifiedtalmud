import VerifiedTalmud.Catalog
/-! 40b:6–7. Suppose the mixture can be sold. Under that assumption, withholding the lees until later changes their saleability exactly if they cannot be sold separately. Model a householder’s preference and a waiver as independent facts. With the preference fixed, both possible waiver statuses remain consistent. -/
namespace Talmud.LeesAndResaleObjection
open Catalog

def paragraph6 : List String := ["לדברי", "רבי", "יהודה", "מותר", "לערב", "שמרים", "והיינו", "טעמא", "דמקבל", "דאמר", "ליה", "אי", "בעי", "לערובי", "לך", "מי", "לא", "ערבי", "לך", "השתא", "נמי", "קביל"]
def paragraph7 : List String := ["ולימא", "ליה", "אי", "ערבת", "ליה", "הוה", "מזדבן", "לי", "השתא", "מאי", "אעביד", "ליה", "לחודיה", "לא", "מזדבן", "לי", "בבעל", "הבית", "עסקינן", "דניחא", "ליה", "בצילא", "ולימא", "ליה", "מדלא", "ערבית", "לי", "אחולי", "אחלת", "לי"]

def words : List String := paragraph6 ++ paragraph7
def resale (mixed separate : Bool) := mixed || separate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (alone : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 6 = ["אי", "ערבת", "ליה", "הוה", "מזדבן", "לי"] ∧
     (words.drop 34).take 4 = ["לחודיה", "לא", "מזדבן", "לי"]) ∧
    (resale true alone ≠ resale false alone ↔ alone = false) := by
  refine ⟨by decide, ?_⟩
  cases alone <;> decide

theorem consequence (clear waiver : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 38).take 6 = ["בבעל", "הבית", "עסקינן", "דניחא", "ליה", "בצילא"] ∧
     (words.drop 49).take 3 = ["אחולי", "אחלת", "לי"]) ∧
    ((clear = true ∧ waiver = true) ∨ (clear = true ∧ waiver = false) ↔ clear = true) := by
  refine ⟨by decide, ?_⟩
  cases clear <;> cases waiver <;> decide

end Talmud.LeesAndResaleObjection
