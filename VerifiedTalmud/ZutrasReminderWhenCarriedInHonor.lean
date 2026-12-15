import VerifiedTalmud.Catalog
/-! 87a:1. Model the warning with an arbitrary finite last day. The verse gives no numerical duration. Construct a finite horizon covering every observed day through n but excluding a later one. This illustrates the warning rather than dating the episode. -/
namespace Talmud.ZutrasReminderWhenCarriedInHonor
open Catalog

def words : List String := ["בצבו", "נפשיה", "לקטלא", "נפיק", "וצבו", "ביתיה", "לית", "הוא", "עביד", "וריקן", "לביתיה", "אזיל", "ולואי", "שתהא", "ביאה", "כיציאה", "וכי", "הוי", "חזי", "אמבוהא", "אבתריה", "אמר", "(איוב", "כ,", "ו)", "אם", "יעלה", "לשמים", "שיאו", "וראשו", "לעב", "יגיע", "כגללו", "לנצח", "יאבד", "רואיו", "יאמרו", "איו", "רב", "זוטרא", "כי", "הוו", "מכתפי", "ליה", "בשבתא", "דריגלא", "הוה", "אמר", "(משלי", "כז,", "כד)", "כי", "לא", "לעולם", "חסן", "ואם", "נזר", "לדור", "ודור"]

abbrev endures (throughDay day : Nat) := day ≤ throughDay

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra1» then decide ((words.drop 38).take 2 = ["רב", "זוטרא"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rav-zutra1» = true ∧
     (words.drop 38).take 8 = ["רב", "זוטרא", "כי", "הוו", "מכתפי", "ליה", "בשבתא", "דריגלא"] ∧
     (words.drop 51).take 4 = ["כי", "לא", "לעולם", "חסן"]) ∧
    (endures t t ∧ ¬ endures t (t+1)) := by
  refine ⟨by decide, ?_⟩
  unfold endures; omega

theorem consequence (n : Nat) :
    (inPassage «rav-zutra1» = true ∧
     (words.drop 55).take 4 = ["ואם", "נזר", "לדור", "ודור"]) ∧
    (∃ t : Nat, (∀ d : Nat, d ≤ n → endures t d) ∧ ¬ endures t (n+1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨n, ?_, ?_⟩ <;> unfold endures <;> omega

end Talmud.ZutrasReminderWhenCarriedInHonor
