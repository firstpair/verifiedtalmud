import VerifiedTalmud.Catalog
/-! 4b:22. A true flag denotes the division of the verse used in the West, which attaches the call to rise to what follows. Rav Naḥman bar Yitzḥak adds that David supplied support in the following verse of the psalm. The model compares the two readings only. -/
namespace Talmud.WesternReadingOfFall
open Catalog

def words : List String := ["במערבא", "מתרצי", "לה", "הכי", "נפלה", "ולא", "תוסיף", "לנפול", "עוד", "קום", "בתולת", "ישראל", "אמר", "רב", "נחמן", "בר", "יצחק", "אפילו", "הכי", "חזר", "דוד", "וסמכן", "ברוח", "הקדש", "שנא'", "(תהלים", "קמה,", "יד)", "סומך", "ה'", "לכל", "הנופלים:"]

abbrev rises (western : Bool) := western

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 14).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «king-david» then decide ((words.drop 20).take 1 = ["דוד"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 4).take 8 = ["נפלה", "ולא", "תוסיף", "לנפול", "עוד", "קום", "בתולת", "ישראל"]) ∧
    (rises w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 19).take 5 = ["חזר", "דוד", "וסמכן", "ברוח", "הקדש"]) ∧
    (rises a ≠ rises b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WesternReadingOfFall
