import VerifiedTalmud.Catalog
/-! 16b:10–11. A true flag marks a slave or maidservant. Count the upper room, the anteroom and the hall as one each. -/
namespace Talmud.MourningForSlaves
open Catalog

def paragraph10 : List String := ["ת\"ר", "עבדים", "ושפחות", "אין", "עומדין", "עליהם", "בשורה", "ואין", "אומרים", "עליהם", "ברכת", "אבלים", "ותנחומי", "אבלים"]
def paragraph11 : List String := ["מעשה", "ומתה", "שפחתו", "של", "רבי", "אליעזר", "נכנסו", "תלמידיו", "לנחמו", "כיון", "שראה", "אותם", "עלה", "לעלייה", "ועלו", "אחריו", "נכנס", "לאנפילון", "נכנסו", "אחריו", "נכנס", "לטרקלין", "נכנסו", "אחריו", "אמר", "להם", "כמדומה", "אני", "שאתם", "נכוים", "בפושרים", "עכשיו", "אי", "אתם", "נכוים", "אפילו", "בחמי", "חמין", "לא", "כך", "שניתי", "לכם", "עבדים", "ושפחות", "אין", "עומדין", "עליהם", "בשורה", "ואין", "אומרים", "עליהם", "ברכת", "אבלים", "ולא", "תנחומי", "אבלים", "אלא", "מה", "אומרים", "עליהם", "כשם", "שאומרים", "לו", "לאדם", "על", "שורו", "ועל", "חמורו", "שמתו", "המקום", "ימלא", "לך", "חסרונך", "כך", "אומרים", "לו", "על", "עבדו", "ועל", "שפחתו", "המקום", "ימלא", "לך", "חסרונך"]

def words : List String := paragraph10 ++ paragraph11
abbrev mournersRow (slave : Bool) := !slave

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 18).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 6 = ["עבדים", "ושפחות", "אין", "עומדין", "עליהם", "בשורה"]) ∧
    (mournersRow s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 26).take 2 = ["עלה", "לעלייה"] ∧
     (words.drop 30).take 2 = ["נכנס", "לאנפילון"] ∧
     (words.drop 34).take 2 = ["נכנס", "לטרקלין"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MourningForSlaves
