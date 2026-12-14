import VerifiedTalmud.Catalog
/-! 17a:13–14. The flags record striking a son and the son being grown. The maidservant of Rabbi’s household pronounced a ban on this ground. The man who ate the figs distinguishes a monetary liability from an offence that warrants a ban. -/
namespace Talmud.BanForBlowAndFigs
open Catalog

def paragraph13 : List String := ["שפחה", "של", "בית", "רבי", "מאי", "היא", "דאמתא", "דבי", "רבי", "חזיתיה", "לההוא", "גברא", "דהוה", "מחי", "לבנו", "גדול", "אמרה", "ליהוי", "ההוא", "גברא", "בשמתא", "דקעבר", "משום", "(ויקרא", "יט,", "יד)", "ולפני", "עור", "לא", "תתן", "מכשול", "דתניא", "ולפני", "עור", "לא", "תתן", "מכשול", "במכה", "לבנו", "גדול", "הכתוב", "מדבר"]
def paragraph14 : List String := ["ריש", "לקיש", "הוה", "מנטר", "פרדיסא", "אתא", "ההוא", "גברא", "וקאכיל", "תאיני", "רמא", "ביה", "קלא", "ולא", "אשגח", "ביה", "אמר", "ליהוי", "ההוא", "גברא", "בשמתא", "א\"ל", "אדרבה", "ליהוי", "ההוא", "גברא", "בשמתא", "אם", "ממון", "נתחייבתי", "לך", "נידוי", "מי", "נתחייבתי", "לך"]

def words : List String := paragraph13 ++ paragraph14
abbrev stumbling (strikes adultSon : Bool) := strikes && adultSon
abbrev banDue (_owesMoney banOffence : Bool) := banOffence

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 2 = ["דבי", "רבי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 42).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 37).take 5 = ["במכה", "לבנו", "גדול", "הכתוב", "מדבר"]) ∧
    (stumbling s a = true ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 69).take 8 = ["אם", "ממון", "נתחייבתי", "לך", "נידוי", "מי", "נתחייבתי", "לך"]) ∧
    (banDue m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BanForBlowAndFigs
