import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 39a:8. Rav’s reported ideal divides the fringe into a wound third and two loose thirds.
MODEL: Use integral lengths with positive total and distinguish this ideal from mere validity, which the report also grants to majority winding.
-/
namespace Talmud.FringeIdealRatio
open Catalog

def test (v : Person) (x y : Nat) := v=«rav» ∧ (0<x+y ∧ 3*x=x+y ∧ 3*y=2*(x+y))

def attribution8 : List String := ["רב", "חייא", "בריה", "דרב", "נתן", "מתני", "הכי", "אמר", "רב", "הונא", "אמר", "רב", "ששת", "אמר", "רב", "ירמיה", "בר", "אבא", "אמר", "רב", "תכלת", "שכרך", "רובה", "כשרה", "ואפילו", "לא", "כרך", "בה", "אלא", "חוליא", "אחת", "כשרה", "ונויי", "תכלת", "שליש", "גדיל", "ושני", "שלישי", "ענף"]

def participant (p : Person) : Bool :=
  if p = «rav-hiyya-son-of-rav-natan» then decide ((attribution8.drop 0).take 5 = ["רב", "חייא", "בריה", "דרב", "נתן"]) else
  if p = «rav-huna» then decide ((attribution8.drop 8).take 2 = ["רב", "הונא"]) else
  if p = «rav-sheshet» then decide ((attribution8.drop 11).take 2 = ["רב", "ששת"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((attribution8.drop 14).take 4 = ["רב", "ירמיה", "בר", "אבא"]) else
  false

theorem criterion (x y : Nat) :
    (participant «rav-hiyya-son-of-rav-natan» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-sheshet» = true ∧
     participant «rav-yirmeyah-b-abba» = true) ∧
    (test «rav» x y ↔ x>0 ∧ y=2*x) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem boundary (x y a b : Nat) (h : test «rav» x y) (q : test «rav» a b) (t : x+y=a+b) :
    (participant «rav-hiyya-son-of-rav-natan» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-sheshet» = true ∧
     participant «rav-yirmeyah-b-abba» = true) ∧
    (x=a ∧ y=b ∧ x<y) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.FringeIdealRatio
