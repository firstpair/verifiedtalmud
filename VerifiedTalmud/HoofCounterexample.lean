import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HoofCounterexample
open Catalog
set_option autoImplicit false

/- Number of hoof parts is the proposed classifier, not a measurement protocol. -/
def hoofTest (young dam : Nat) := dam = 4 ∧ (young = 4 ∨ young = 8)

def objection (p : Person) (young dam : Nat) (impure : Prop) :=
  p = «rav-achadvoi-b-ami» ∧ impure ∧ ¬hoofTest young dam

def attribution4 : List String := ["ור'", "יוסי", "הגלילי", "מאי", "טעמא", "אמר", "ר'", "יצחק", "דאמר", "קרא", "(ויקרא", "יא,", "כז)", "וכל", "הולך", "על", "כפיו", "בכל", "החיה", "ההולכת", "וגו'", "מהלכי", "כפים", "בחיה", "טמאתי", "לך"]
def attribution7 : List String := ["קלוט", "במעי", "קלוטה", "ליטמא", "דמהלכי", "ארבע", "במהלכי", "ארבע", "הוא", "להכי", "אהני", "ק\"ו", "דרב", "חסדא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((attribution4.drop 0).take 3 = ["ור'", "יוסי", "הגלילי"]) else
  if p = «rabbi-yitzhak» then decide ((attribution4.drop 6).take 2 = ["ר'", "יצחק"]) else
  if p = «rav-chisda» then decide ((attribution7.drop 12).take 2 = ["דרב", "חסדא"]) else
  false

theorem extension_fails :
    (participant «rabbi-yose-hagelili» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rav-chisda» = true) ∧
    (objection «rav-achadvoi-b-ami» 8 8 True ∧ hoofTest 8 4) := by
  refine ⟨by decide, ?_⟩
  simp [objection,hoofTest]

def maternal (p : Person) (nonKosher : Prop) := p = «rav-nahman-b-yitzhak» ∧ nonKosher

theorem no_classifier :
    (participant «rabbi-yose-hagelili» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rav-chisda» = true) ∧
    (¬∃ f : Nat → Nat → Prop, ∀ nonKosher : Prop,
      f 4 4 ↔ maternal «rav-nahman-b-yitzhak» nonKosher) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,a⟩
  have x := a True
  have y := a False
  simp [maternal] at x y
  exact y x

end Talmud.HoofCounterexample
