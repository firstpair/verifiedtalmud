import VerifiedTalmud.Catalog
/-! 151a:8–10. The flag records that the giver could retract on recovering. Rav Naḥman reports that Shmuel said so explicitly for both cases. -/
namespace Talmud.DeathbedGiftRetraction
open Catalog

def paragraph8 : List String := ["אתא", "רב", "ששת", "לקמיה", "דרב", "נחמן", "אמר", "ליה", "מאי", "טעמא", "אוקמיה", "מר", "לרב", "עוקבא", "בר", "חמא", "אי", "משום", "דהדרא", "בה", "והא", "שכיבא", "אמר", "ליה", "הכי", "אמר", "שמואל", "כל", "שאילו", "עמד", "חוזר", "חוזר", "במתנתו"]
def paragraph9 : List String := ["אימור", "דאמר", "שמואל", "לעצמו", "לאחר", "מי", "אמר", "אמר", "ליה", "בפירוש", "אמר", "שמואל", "בין", "לעצמו", "בין", "לאחר"]
def paragraph10 : List String := ["אימיה", "דרב", "עמרם", "חסידא", "הוה", "לה", "מלוגא", "דשטראי", "כי", "קא", "שכבא", "אמרה", "ליהוי", "לעמרם", "ברי", "אתו", "אחוה", "לקמיה", "דרב", "נחמן", "אמרו", "ליה", "והא", "לא", "משך", "אמר", "להו", "דברי", "שכיב", "מרע", "ככתובין", "וכמסורין", "דמו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mayRetract (wouldOnRecovery : Bool) := wouldOnRecovery
abbrev shmuelScope (_toAnother : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 1 = ["ששת"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 1 = ["נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 26).take 1 = ["שמואל"]) else
  if p = «rav-amram-the-pious» then decide ((words.drop 51).take 2 = ["עמרם", "חסידא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-amram-the-pious» = true ∧
     (words.drop 27).take 6 = ["כל", "שאילו", "עמד", "חוזר", "חוזר", "במתנתו"]) ∧
    (mayRetract r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-amram-the-pious» = true ∧
     (words.drop 45).take 4 = ["בין", "לעצמו", "בין", "לאחר"]) ∧
    (shmuelScope a = shmuelScope b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DeathbedGiftRetraction
