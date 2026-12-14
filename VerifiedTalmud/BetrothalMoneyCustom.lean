import VerifiedTalmud.Catalog
/-! 145a:3. Take a maneh as one hundred and both sums in the same coin. A true flag marks a place with the custom to return it. Both Rabbi Natan and Rabbi Yehuda HaNasi state this rule here. -/
namespace Talmud.BetrothalMoneyCustom
open Catalog

def words : List String := ["לימא", "תנו", "לי", "בעלי", "ואשמח", "עמו", "תנאי", "היא", "דתניא", "המארס", "את", "האשה", "בתולה", "גובה", "מאתים", "ואלמנה", "מנה", "מקום", "שנהגו", "להחזיר", "קדושין", "מחזירין", "מקום", "שנהגו", "שלא", "להחזיר", "קדושין", "אין", "מחזירין", "דברי", "רבי", "נתן", "רבי", "יהודה", "הנשיא", "אומר", "באמת", "אמרו", "מקום", "שנהגו", "להחזיר", "מחזירין", "מקום", "שנהגו", "שלא", "להחזיר", "אין", "מחזירין"]

abbrev returned (custom : Bool) := custom

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 31).take 1 = ["נתן"]) else
  if p = «rabi» then decide ((words.drop 33).take 2 = ["יהודה", "הנשיא"]) else
  false

theorem textualCase (v w : Nat) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 12).take 5 = ["בתולה", "גובה", "מאתים", "ואלמנה", "מנה"]) ∧
    (v = 200 → w = 100 → v = 2*w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 17).take 5 = ["מקום", "שנהגו", "להחזיר", "קדושין", "מחזירין"]) ∧
    (returned c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BetrothalMoneyCustom
