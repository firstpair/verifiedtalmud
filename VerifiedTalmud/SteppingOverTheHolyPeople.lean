import VerifiedTalmud.Catalog
/-! 105b:10–11. The flag records that the assembly needs the person. His reply turns the rebuke back on Abdan. Add the two sons and the two daughters-in-law. Abdan is not linked to a catalog entry here. -/
namespace Talmud.SteppingOverTheHolyPeople
open Catalog

def paragraph10 : List String := ["אמר", "ליה", "תא", "לא", "צריכת", "כבר", "הורה", "זקן", "קמפסע", "אבדן", "ואתי", "אמר", "ליה", "רבי", "ישמעאל", "בר'", "יוסי", "מי", "שצריך", "לו", "עם", "קדוש", "יפסע", "על", "ראשי", "עם", "קדוש", "מי", "שאין", "צריך", "לו", "עם", "קדוש", "היאך", "יפסע", "על", "ראשי", "עם", "קדוש"]
def paragraph11 : List String := ["אמר", "ליה", "רבי", "לאבדן", "קום", "בדוכתיך", "תאנא", "באותה", "שעה", "נצטרע", "אבדן", "וטבעו", "שני", "בניו", "ומאנו", "שתי", "כלותיו", "אמר", "רב", "נחמן", "בר", "יצחק", "בריך", "רחמנא", "דכספיה", "לאבדן", "בהאי", "עלמא"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayStep (needed : Bool) := needed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 14).take 3 = ["ישמעאל", "בר'", "יוסי"]) else
  if p = «rabi» then decide ((words.drop 39).take 4 = ["אמר", "ליה", "רבי", "לאבדן"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 58).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 17).take 10 = ["מי", "שצריך", "לו", "עם", "קדוש", "יפסע", "על", "ראשי", "עם", "קדוש"]) ∧
    (mayStep n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s d : Nat) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 50).take 6 = ["וטבעו", "שני", "בניו", "ומאנו", "שתי", "כלותיו"]) ∧
    (s = 2 → d = 2 → s + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SteppingOverTheHolyPeople
