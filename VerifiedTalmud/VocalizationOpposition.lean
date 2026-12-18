import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 7b:17-19. Rav Hiyya bar Ashi transmits Rav’s contrast between consonantal tradition and vocalized reading in Rabbi’s dispute with the Sages.
MODEL: Test just the two cases of the Mishnah by taking c as the reading based on consonants, t as the second case and e as the exile outcome. Do not extend to other disputes over readings.
-/
namespace Talmud.VocalizationOpposition
open Catalog

def test (v w : Person) (c t e : Prop) := v=«rav-chiya-b-ashi» ∧ w=«rav» ∧ (e ↔ (c ↔ t))

def attribution19 : List String := ["אמר", "רב", "חייא", "בר", "אשי", "אמר", "רב", "ושניהם", "מקרא", "אחד", "דרשו", "ונשל", "הברזל", "מן", "העץ", "רבי", "סבר", "יש", "אם", "למסורת", "ונישל", "כתיב", "ורבנן", "סברי", "יש", "אם", "למקרא", "ונשל", "קרינן"]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution19.drop 15).take 2 = ["רבי", "סבר"]) else
  false

theorem criterion (c t e : Prop) (h : test «rav-chiya-b-ashi» «rav» c t e) :
    (participant «rabi» = true) ∧
    (test «rav-chiya-b-ashi» «rav» (¬c) t (¬e) ∧ ¬test «rav-chiya-b-ashi» «rav» (¬c) t e) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-chiya-b-ashi»,«rav»] at * <;> grind

theorem boundary (c t e : Prop) (h : test «rav-chiya-b-ashi» «rav» c t e) :
    (participant «rabi» = true) ∧
    (test «rav-chiya-b-ashi» «rav» (¬c) (¬t) e ∧ ¬test «rav-chiya-b-ashi» «rav» c (¬t) e) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-chiya-b-ashi»,«rav»] at * <;> grind

end Talmud.VocalizationOpposition
