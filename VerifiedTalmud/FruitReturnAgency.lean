import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 41b:28-29. Rav Pappa retains the produce’s place while the objection quotes Rabbi Nehemiah and Rabbi Eliezer ben Yaakov.
MODEL: Compare recovery upon return, assuming removal beyond the boundary. Track the human returner’s intentionality, without inferring a rule for eating.
-/
namespace Talmud.FruitReturnAgency
open Catalog

def test (v : Person) (r i : Prop) := r ∧ (v=«rav-pappa» ∨ (v=«rabbi-nehemiyah» ∨ v=«eliezer-ben-yaakov-eruvin-41b») ∧ ¬i)

def attribution29 : List String := ["איתיביה", "רב", "יוסף", "בר", "שמעיה", "לרב", "פפא", "ר'", "נחמיה", "ור'", "אליעזר", "בן", "יעקב", "אומרים", "לעולם", "אסורין", "עד", "שיחזרו", "למקומן", "שוגגין", "בשוגג", "אין", "במזיד", "לא"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-shemaya» then decide ((attribution29.drop 1).take 4 = ["רב", "יוסף", "בר", "שמעיה"]) else
  if p = «eliezer-ben-yaakov-eruvin-41b» then decide ((attribution29.drop 9).take 4 = ["ור'", "אליעזר", "בן", "יעקב"]) else
  false

theorem criterion (r i : Prop) :
    (participant «rav-yosef-b-shemaya» = true ∧
     participant «eliezer-ben-yaakov-eruvin-41b» = true) ∧
    ((test «rabbi-nehemiyah» r i ↔ test «eliezer-ben-yaakov-eruvin-41b» r i) ∧ (test «rav-pappa» r i ∧ ¬test «rabbi-nehemiyah» r i ↔ r ∧ i)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rabbi-nehemiyah»,«eliezer-ben-yaakov-eruvin-41b»] at * <;> grind

theorem boundary (r i : Prop) :
    (participant «rav-yosef-b-shemaya» = true ∧
     participant «eliezer-ben-yaakov-eruvin-41b» = true) ∧
    ((test «rabbi-nehemiyah» r i ↔ test «eliezer-ben-yaakov-eruvin-41b» r i) ∧ (test «rav-pappa» r i ↔ (test «rabbi-nehemiyah» r i ∨ test «rabbi-nehemiyah» r (¬i)))) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rabbi-nehemiyah»,«eliezer-ben-yaakov-eruvin-41b»] at * <;> grind

end Talmud.FruitReturnAgency
