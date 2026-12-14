import VerifiedTalmud.Catalog
/-! 84b:8–9. The first flag marks the man as against the woman; the second marks the fit party. Rav Yehuda reports this in Rav’s name, and the Gemara says the clause of the mishna was needed to teach it. -/
namespace Talmud.FitWomenNotWarned
open Catalog

def paragraph8 : List String := ["אטו", "חייבי", "לאוין", "מי", "לא", "קתני", "והדר", "תני", "והא", "קתני", "כהן", "הדיוט", "שנשא", "אלמנה", "וחלל", "שנשא", "כשרה"]
def paragraph9 : List String := ["ההוא", "איצטריכא", "ליה", "לאשמועינן", "כדרב", "יהודה", "אמר", "רב", "דאמר", "רב", "יהודה", "אמר", "רב", "לא", "הוזהרו", "כשרות", "להנשא", "לפסולין"]

def words : List String := paragraph8 ++ paragraph9
abbrev warned (man fitForPriesthood : Bool) := man && fitForPriesthood

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 22).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 28).take 3 = ["אמר", "רב", "לא"]) else
  false

theorem textualCase (m f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 3 = ["וחלל", "שנשא", "כשרה"]) ∧
    (warned m f = true ↔ m = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 5 = ["לא", "הוזהרו", "כשרות", "להנשא", "לפסולין"]) ∧
    (warned false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FitWomenNotWarned
