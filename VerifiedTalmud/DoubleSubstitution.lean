import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DoubleSubstitution
open Catalog

/- SOURCE: Zevachim 30b:3–5.
MODELING: Yohanan reports agreement on explicit sequencing and explicit dependence. Compare Meir and Yose on whether both designations take effect under the repeated formula, treating explicit sequencing as the default remaining case. -/

def doubleSubstitution (p : Person) (linked : Prop) (repeated : Prop) :=
 (p=«rabbi-meir» ∧ (linked)) ∨ (p=«rabbi-yose-b-chalafta» ∧ (linked ∨ repeated))

def attribution3 : List String := ["דאמר", "רבי", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן", "הכל", "מודים", "היכא", "דאמר", "תחול", "זו", "ואחר", "כך", "(אמר)", "תחול", "זו", "דברי", "הכל", "לא", "חיילא", "לא", "תחול", "זו", "אלא", "א\"כ", "חלה", "זו", "דברי", "הכל", "חיילא"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((attribution3.drop 1).take 4 = ["רבי", "יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem contrast (linked : Prop) (repeated : Prop) : (participant «rav-yitzhak-b-yosef» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (doubleSubstitution «rabbi-yose-b-chalafta» linked repeated ∧ ¬doubleSubstitution «rabbi-meir» linked repeated ↔ repeated ∧ ¬linked) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold doubleSubstitution; grind

theorem intersection (linked : Prop) (repeated : Prop) : (participant «rav-yitzhak-b-yosef» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((doubleSubstitution «rabbi-meir» linked repeated ↔ doubleSubstitution «rabbi-yose-b-chalafta» linked repeated) ↔ ¬repeated ∨ linked) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold doubleSubstitution; grind

end Talmud.DoubleSubstitution
