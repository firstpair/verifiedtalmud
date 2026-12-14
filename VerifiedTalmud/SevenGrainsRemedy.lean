import VerifiedTalmud.Catalog
/-! 70a:2–3. This is a hypothetical division of the stated count. The remedy itself does not divide the grains. The flag records feeding fatty meat roasted on coals with undiluted wine. Survival is denied either way. Only the chance to instruct his household depends on it. -/
namespace Talmud.SevenGrainsRemedy
open Catalog

def paragraph2 : List String := ["לחזזיתא", "ליתי", "שב", "חיטי", "ארזנייתא", "וניקלינהו", "אמרא", "חדתא", "ונפיק", "משחא", "מינייהו", "ונישוף", "רב", "שימי", "בר", "אשי", "עבד", "ליה", "לההוא", "עובד", "כוכבים", "לדבר", "אחר", "ואיתסי"]
def paragraph3 : List String := ["אמר", "שמואל", "האי", "מאן", "דמחו", "ליה", "באלונכי", "דפרסאי", "מיחייא", "לא", "חיי", "אדהכי", "והכי", "ניספו", "ליה", "בשרא", "שמינא", "אגומרי", "וחמרא", "חייא", "אפשר", "דחיי", "פורתא", "ומפקיד", "אביתיה"]

def words : List String := paragraph2 ++ paragraph3
abbrev survives (_fed : Bool) := false
abbrev canInstruct (fed : Bool) := fed

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 13).take 3 = ["שימי", "בר", "אשי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 4 = ["ליתי", "שב", "חיטי", "ארזנייתא"]) ∧
    (a + b = 7 → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 3 = ["מיחייא", "לא", "חיי"] ∧
     (words.drop 44).take 5 = ["אפשר", "דחיי", "פורתא", "ומפקיד", "אביתיה"]) ∧
    (survives f = false ∧ (canInstruct f = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SevenGrainsRemedy
