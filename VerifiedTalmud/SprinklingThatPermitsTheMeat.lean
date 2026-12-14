import VerifiedTalmud.Catalog
/-! 27a:4–5. The first flag marks a sprinkling that permits the meat, the second intent to eat it beyond its time. Only a sprinkling that permits the meat brings on piggul. “If any of the flesh be eaten… it shall be piggul”: only that whose piggul status is caused by the act that permits it. Without the improper intent there is no piggul. -/
namespace Talmud.SprinklingThatPermitsTheMeat
open Catalog

def paragraph4 : List String := ["אמר", "מר", "זוטרא", "זריקה", "דשריא", "בשר", "באכילה", "מייתא", "לידי", "פיגול", "זריקה", "דלא", "שריא", "בשר", "באכילה", "לא", "מייתא", "לידי", "פיגול"]
def paragraph5 : List String := ["א\"ל", "רב", "אשי", "למר", "זוטרא", "מנא", "לך", "הא", "דכתיב", "(ויקרא", "ז,", "יח)", "ואם", "האכל", "יאכל", "מבשר", "זבח", "שלמיו", "פיגול", "יהיה", "מי", "שפיגולו", "גרם", "לו", "יצא", "זה", "שאין", "פיגולו", "גרם", "לו", "אלא", "איסור", "דבר", "אחר", "גרם", "לו"]

def words : List String := paragraph4 ++ paragraph5
abbrev piggul (sprinklingPermitsMeat intentOutsideTime : Bool) := sprinklingPermitsMeat && intentOutsideTime

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 0).take 3 = ["אמר", "מר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 20).take 3 = ["רב", "אשי", "למר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 7 = ["זריקה", "דשריא", "בשר", "באכילה", "מייתא", "לידי", "פיגול"]) ∧
    (piggul true true = true ∧ piggul false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 39).take 4 = ["מי", "שפיגולו", "גרם", "לו"]) ∧
    (piggul s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SprinklingThatPermitsTheMeat
