import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 49b:4. Rav Huna reports Rav’s ascending comparisons for eating porridge.
MODEL: Interpret the two all-the-more expressions as a strict ranking on an integer scale within the three reported cases only.
-/
namespace Talmud.PorridgePreferenceChain
open Catalog

def test (v w : Person) (x y z : Nat) := v=«rav» ∧ w=«rav-huna» ∧ (x<y ∧ y<z)

def attribution4 : List String := ["רבא", "אכליה", "בחסיסי", "רבה", "בר", "רב", "הונא", "אשכחי'", "לרב", "הונא", "דקאכיל", "דייסא", "באצבעתיה", "אמ'", "ליה", "אמאי", "קאכיל", "מר", "בידיה", "א\"ל", "הכי", "אמר", "רב", "דייסא", "באצבעתא", "בסים", "וכל", "דכן", "בתרתין", "וכל", "דכן", "בתלת"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution4.drop 0).take 1 = ["רבא"]) else
  if p = «rabbah-b-rav-huna» then decide ((attribution4.drop 3).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem criterion (x y z : Nat) (h : test «rav» «rav-huna» x y z) :
    (participant «rava» = true ∧
     participant «rabbah-b-rav-huna» = true) ∧
    (z≥x+2 ∧ y-x≤z-x-1) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rav-huna»] at * <;> omega

theorem boundary (x y z : Nat) (h : test «rav» «rav-huna» x y z) :
    (participant «rava» = true ∧
     participant «rabbah-b-rav-huna» = true) ∧
    (z=x+2 ↔ y=x+1 ∧ z=y+1) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rav-huna»] at * <;> omega

end Talmud.PorridgePreferenceChain
