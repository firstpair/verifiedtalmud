import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 14b:6-7. Rav Pappa infers night consecration from the eligibility of independent libations for night offering.
MODEL: Test the reported implication and the supporting rule for daytime-only offerings. Consecration here is in a service vessel.
-/
namespace Talmud.NightLibationBridge
open Catalog

def test (v : Person) (offerNight consecrateNight bridge : Prop) := v=«rav-pappa» ∧ (bridge → (offerNight → consecrateNight)) ∧ (¬offerNight → ¬consecrateNight)

def attribution7 : List String := ["אמר", "ליה", "רב", "יוסף", "בריה", "דרב", "שמעיה", "לרב", "פפא", "תניא", "דמסייע", "לך", "זה", "הכלל", "כל", "הקרב", "ביום", "אינו", "קדוש", "אלא", "ביום", "וכל", "הקרב", "בלילה", "קדוש", "(בין", "ביום", "בין)", "בלילה"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-shemaya» then decide ((attribution7.drop 2).take 3 = ["רב", "יוסף", "בריה"]) else
  if p = «rav-shemaya» then decide ((attribution7.drop 5).take 2 = ["דרב", "שמעיה"]) else
  false

theorem criterion (o c : Prop) :
    (participant «rav-yosef-b-shemaya» = true ∧
     participant «rav-shemaya» = true) ∧
    (test «rav-pappa» o c True ↔ (o ↔ c)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (o c : Prop) :
    (participant «rav-yosef-b-shemaya» = true ∧
     participant «rav-shemaya» = true) ∧
    (test «rav-pappa» o c False ∧ ¬test «rav-pappa» o c True ↔ o ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.NightLibationBridge
