import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 5a:14-16. Rabbi Hiyya bar Abba reports Rabbi Yohanan’s inclusive answer to separate study and prayer tests.
MODEL: Toggle the inclusive rejoinder with h, and select study rather than prayer with r. In the class at issue an interruption does not itself exclude. Neither initial view is assigned to a particular speaker.
-/
namespace Talmud.StudyPrayerInterruptions
open Catalog

def test (v w : Person) (h r s p : Prop) := v=«rabbi-chiyya-b-abba» ∧ w=«rabbi-yochanan-b-napacha» ∧ (h ∨ (r → ¬s) ∧ (¬r → ¬p))

def attribution14 : List String := ["פליגי", "בה", "רבי", "יעקב", "בר", "אידי", "ורבי", "אחא", "בר", "חנינא", "חד", "אמר", "אלו", "הם", "יסורין", "של", "אהבה", "כל", "שאין", "בהן", "בטול", "תורה", "שנאמר", "(תהלים", "צד,", "יב)", "אשרי", "הגבר", "אשר", "תיסרנו", "יה", "ומתורתך", "תלמדנו"]
def attribution16 : List String := ["אמר", "להו", "רבי", "אבא", "בריה", "דר'", "חייא", "בר", "אבא", "הכי", "אמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "אלו", "ואלו", "יסורין", "של", "אהבה", "הן", "שנאמר", "כי", "את", "אשר", "יאהב", "ה'", "יוכיח"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-idi» then decide ((attribution14.drop 2).take 4 = ["רבי", "יעקב", "בר", "אידי"]) else
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((attribution14.drop 6).take 4 = ["ורבי", "אחא", "בר", "חנינא"]) else
  if p = «rabbi-abba-b-r-hiyya-b-abba» then decide ((attribution16.drop 2).take 7 = ["רבי", "אבא", "בריה", "דר'", "חייא", "בר", "אבא"]) else
  false

theorem criterion (r s p : Prop) :
    (participant «rabbi-yaakov-b-idi» = true ∧
     participant «rabbi-aha-b-rabbi-hanina» = true ∧
     participant «rabbi-abba-b-r-hiyya-b-abba» = true) ∧
    (test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» True r s p ∧ ¬test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» False r s p ↔ (r ∧ s ∨ ¬r ∧ p)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s p : Prop) :
    (participant «rabbi-yaakov-b-idi» = true ∧
     participant «rabbi-aha-b-rabbi-hanina» = true ∧
     participant «rabbi-abba-b-r-hiyya-b-abba» = true) ∧
    ((∀ r : Prop, test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» True r s p ∧ ¬test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» False r s p) ↔ s ∧ p) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have h₁ := h True
    have h₂ := h False
    simp [test] at h₁ h₂
    exact ⟨h₁,h₂⟩
  · intro h r
    simp [test,h.1,h.2]

end Talmud.StudyPrayerInterruptions
