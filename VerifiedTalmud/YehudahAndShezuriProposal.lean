import VerifiedTalmud.Catalog
/-! 20a:2–3. Test the suggested explanation as a proposal. The predicate tracks only liability assigned under this proposed distinction. Compare Rabbi Yehudah and Rabbi Shimon Shezuri only on the proposed ground. Other grounds of liability are outside the predicate. -/
namespace Talmud.YehudahAndShezuriProposal
open Catalog

def paragraph2 : List String := ["ורבי", "יהודה", "מאי", "קאמר", "דפליגי", "בנתכוין", "ללקט", "ענבים", "ולקט", "תאנים", "שחורות", "ולקט", "לבנות", "ענבים", "ותאנים", "שחורות", "ולבנות", "מאי", "ניהו", "שני", "שמות", "היינו", "רבי", "שמעון", "ור\"ש", "שזורי", "רבי", "יהודה", "מאי", "אתא", "לאשמועינן"]
def paragraph3 : List String := ["אלא", "לאו", "מתעסק", "איכא", "בינייהו", "דרבי", "יהודה", "סבר", "מתעסק", "חייב", "ור\"ש", "שזורי", "סברי", "מתעסק", "פטור"]

def words : List String := paragraph2 ++ paragraph3
def underProposal (sage : Person) (incidental : Bool) := incidental && decide (sage = «rabbi-yehudah-b-ilai»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 24).take 2 = ["ור\"ש", "שזורי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 31).take 5 = ["אלא", "לאו", "מתעסק", "איכא", "בינייהו"] ∧
     (words.drop 36).take 5 = ["דרבי", "יהודה", "סבר", "מתעסק", "חייב"]) ∧
    (underProposal «rabbi-yehudah-b-ilai» i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 39).take 2 = ["מתעסק", "חייב"] ∧
     (words.drop 42).take 4 = ["שזורי", "סברי", "מתעסק", "פטור"]) ∧
    (underProposal «rabbi-yehudah-b-ilai» i ≠ underProposal «rabbi-shimon-shezuri» i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.YehudahAndShezuriProposal
