import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 7a:10-12. Rav Huna bar Natan accepts the town list and transmits a reading about jealousy and silence. The reply to Rav Ashi’s parallel uses a grievance over food.
MODEL: Compare the trigger pairs alone. Only the first belongs to the reading Huna reports. Make no prediction of judgment.
-/
namespace Talmud.TownNameReadings
open Catalog

def test (v : Person) (parallel jealousy grievance silent : Prop) := v=«rav-huna-b-rav-natan» ∧ silent ∧ (parallel ∧ grievance ∨ ¬parallel ∧ jealousy)

def attribution10 : List String := ["א\"ל", "רב", "הונא", "בר", "נתן", "לרב", "אשי", "מאי", "דכתיב", "(יהושע", "טו,", "כב)", "קינה", "ודימונה", "ועדעדה", "א\"ל", "מתוותא", "דארץ", "ישראל", "קחשיב"]
def attribution11 : List String := ["א\"ל", "אטו", "אנא", "לא", "ידענא", "דמתוותא", "דא\"י", "קא", "חשיב", "אלא", "רב", "גביהא", "מארגיזא", "אמר", "בה", "טעמא", "כל", "שיש", "לו", "קנאה", "על", "חבירו", "ודומם", "שוכן", "עדי", "עד", "עושה", "לו", "דין"]
def attribution12 : List String := ["א\"ל", "אלא", "מעתה", "(יהושע", "טו,", "לא)", "צקלג", "ומדמנה", "וסנסנה", "הכי", "נמ", "א\"ל", "אי", "הוה", "רב", "גביהא", "מבי", "ארגיזא", "הכא", "הוה", "אמר", "בה", "טעמא", "רב", "אחא", "מבי", "חוזאה", "אמר", "בה", "הכי", "כל", "מי", "שיש", "לו", "צעקת", "לגימא", "על", "חבירו", "ודומם", "שוכן", "בסנה", "עושה", "לו", "דין"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((attribution10.drop 5).take 2 = ["לרב", "אשי"]) else
  if p = «joshua» then decide ((attribution10.drop 9).take 1 = ["(יהושע"]) else
  if p = «rav-geviha-of-argiza» then decide ((attribution11.drop 10).take 3 = ["רב", "גביהא", "מארגיזא"]) else
  if p = «rav-aha-of-bei-hozaa» then decide ((attribution12.drop 23).take 4 = ["רב", "אחא", "מבי", "חוזאה"]) else
  false

theorem criterion (j g s : Prop) :
    (participant «rav-ashi» = true ∧
     participant «joshua» = true ∧
     participant «rav-geviha-of-argiza» = true ∧
     participant «rav-aha-of-bei-hozaa» = true) ∧
    (test «rav-huna-b-rav-natan» False j g s ∧ ¬test «rav-huna-b-rav-natan» True j g s ↔ s ∧ j ∧ ¬g) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (j g s : Prop) :
    (participant «rav-ashi» = true ∧
     participant «joshua» = true ∧
     participant «rav-geviha-of-argiza» = true ∧
     participant «rav-aha-of-bei-hozaa» = true) ∧
    ((test «rav-huna-b-rav-natan» False j g s ↔ test «rav-huna-b-rav-natan» True j g s) ↔ ¬s ∨ (j ↔ g)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.TownNameReadings
