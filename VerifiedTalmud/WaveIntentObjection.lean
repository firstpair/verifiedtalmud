import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 31a:19-21. Rav Nahman answers Rava’s challenge by appealing to immersion of ordinary items under a wave.
MODEL: For a wave of the stipulated volume or larger compare the no-intent rule with an intent requirement. Waiting for the wave supplies intent in the objection. Rava is the questioner, not assigned the final objection.
-/
namespace Talmud.WaveIntentObjection
open Catalog

def test (v w : Person) (r i : Prop) (x : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«rava» ∧ (40≤x ∧ (r → i))

def attribution19 : List String := ["א\"ל", "רבא", "לר\"נ", "לרב", "דאמר", "טהורה", "לביתה", "ואסורה", "לאכול", "בתרומה", "עון", "כרת", "הותרה", "איסור", "מיתה", "מיבעיא"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution19.drop 3).take 2 = ["לרב", "דאמר"]) else
  false

theorem criterion (i : Prop) :
    (participant «rav» = true) ∧
    (test «rav-nachman-b-yaakov» «rava» False i 40 ∧ ¬test «rav-nachman-b-yaakov» «rava» True i 40 ↔ ¬i) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-nachman-b-yaakov»,«rava»] at * <;> grind

theorem boundary (i : Prop) (x : Nat) :
    (participant «rav» = true) ∧
    (test «rav-nachman-b-yaakov» «rava» True i x ∧ test «rav-nachman-b-yaakov» «rava» False i x ↔ i ∧ 40≤x) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-nachman-b-yaakov»,«rava»] at * <;> grind

end Talmud.WaveIntentObjection
