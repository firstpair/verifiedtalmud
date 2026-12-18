import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 71b:16-17. The cited sub-perutah liability of Rabbi Yohanan reported by Rabbi Hiyya bar Abba is used to argue for acquisition, and distress is proposed instead.
MODEL: Test acquisition and distress as candidate explanatory grounds. The argument assumes at least one of these two, without treating liability as a civil transfer rule.
-/
namespace Talmud.DistressAlternative
open Catalog

def test (v w : Person) (l a d : Prop) := v=«rabbi-chiyya-b-abba» ∧ w=«rabbi-yochanan-b-napacha» ∧ (l → a ∨ d)

def attribution16 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ת\"ש", "דאמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "בן", "נח", "נהרג", "על", "פחות", "משוה", "פרוטה", "ולא", "ניתן", "להישבון", "ואי", "אמרת", "משיכה", "בעובד", "כוכבים", "אינה", "קונה", "אמאי", "נהרג"]

def participant (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((attribution16.drop 0).take 4 = ["א\"ל", "רבינא", "לרב", "אשי"]) else
  if p = «rav-ashi» then decide ((attribution16.drop 2).take 3 = ["לרב", "אשי", "ת\"ש"]) else
  false

theorem criterion (l a d : Prop) (h : test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» l a d) (q : l) :
    (participant «ravina-(i)» = true ∧
     participant «rav-ashi» = true) ∧
    ((¬a → d) ∧ (¬d → a)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (l d : Prop) :
    (participant «ravina-(i)» = true ∧
     participant «rav-ashi» = true) ∧
    (test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» l True d ∧ test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» l False d ↔ ¬l ∨ d) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.DistressAlternative
