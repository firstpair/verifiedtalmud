import VerifiedTalmud.Catalog
/-! 62b:1–2. Three: to open the reading, to recite the blessing and to take a fine portion first. The first flag marks a Torah scholar, the second a tax listed in Ezra 7:24 (minda, belo and halakh: the king’s portion, the head tax and the arnona). Rava permits the scholar to refuse these. The explanation of the three words is cited from “Rabbi Yehuda” (א"ר יהודה), left unnamed because the abbreviation may be Rav or Rabbi Yehuda. -/
namespace Talmud.TaxesTheScholarNeedNotPay
open Catalog

def paragraph1 : List String := ["לפתוח", "ראשון", "ולברך", "ראשון", "וליטול", "מנה", "יפה", "ראשון"]
def paragraph2 : List String := ["אמר", "רבא", "שרי", "ליה", "לצורבא", "מרבנן", "למימר", "לא", "יהיבנא", "אכרגא", "דכתיב", "(עזרא", "ז,", "כד)", "מנדה", "בלו", "והלך", "לא", "שליט", "למירמא", "עליהון", "וא\"ר", "יהודה", "מנדה", "זו", "מנת", "המלך", "בלו", "זו", "כסף", "גולגלתא", "והלך", "זו", "ארנונא"]

def words : List String := paragraph1 ++ paragraph2
abbrev exempt (scholar taxIsListed : Bool) : Bool := scholar && taxIsListed
abbrev priorities : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["לפתוח", "ראשון", "ולברך", "ראשון", "וליטול", "מנה", "יפה", "ראשון"]) ∧
    (priorities = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 7 = ["מנדה", "בלו", "והלך", "לא", "שליט", "למירמא", "עליהון"]) ∧
    (exempt s t = true ↔ (s = true ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.TaxesTheScholarNeedNotPay
