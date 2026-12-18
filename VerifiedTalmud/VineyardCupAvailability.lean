import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 150b:11. Rabbi Natan bar Ami answers the field objection by locating the case among winepresses.
MODEL: For this answer model a required cup that may be carried in or supplied locally. Assume the separation rite is then performed and hold other conditions fixed.
-/
namespace Talmud.VineyardCupAvailability
open Catalog

def test (v : Person) (c p n : Prop) := v=«rabbi-natan-bar-ami» ∧ (n ∧ (c ∨ p))

def attribution11 : List String := ["אבל", "מחשיכין:", "ואע\"ג", "דלא", "אבדיל", "והאמר", "רבי", "אלעזר", "בן", "אנטיגנוס", "משום", "רבי", "אליעזר", "בן", "יעקב", "אסור", "לו", "לאדם", "שיעשה", "חפציו", "קודם", "שיבדיל", "וכי", "תימא", "דאבדיל", "בתפלה", "והאמר", "רב", "יהודה", "אמר", "שמואל", "המבדיל", "בתפלה", "צריך", "שיבדיל", "על", "הכוס", "וכי", "תימא", "דאבדיל", "על", "הכוס", "כוס", "בשדה", "מי", "איכא", "תרגמא", "רבי", "נתן", "בר", "אמי", "קמיה", "דרבא", "בין", "הגיתות", "שנו"]

def participant (p : Person) : Bool :=
  if p = «rebbi-eleazar-b-antigonos» then decide ((attribution11.drop 6).take 4 = ["רבי", "אלעזר", "בן", "אנטיגנוס"]) else
  if p = «eliezer-ben-yaakov-havdala» then decide ((attribution11.drop 11).take 4 = ["רבי", "אליעזר", "בן", "יעקב"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution11.drop 27).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution11.drop 30).take 1 = ["שמואל"]) else
  if p = «rava» then decide ((attribution11.drop 52).take 1 = ["דרבא"]) else
  false

theorem criterion (c n : Prop) :
    (participant «rebbi-eleazar-b-antigonos» = true ∧
     participant «eliezer-ben-yaakov-havdala» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rava» = true) ∧
    ((test «rabbi-natan-bar-ami» c True n ∧ ¬test «rabbi-natan-bar-ami» c False n) ↔ n ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (c p n : Prop) (h : test «rabbi-natan-bar-ami» c p n) :
    (participant «rebbi-eleazar-b-antigonos» = true ∧
     participant «eliezer-ben-yaakov-havdala» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rava» = true) ∧
    ((test «rabbi-natan-bar-ami» False p n ∧ test «rabbi-natan-bar-ami» c False n) ↔ c ∧ p) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.VineyardCupAvailability
