import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 34a:6-9. Rav Huna treats all the middle blessings as one blessing in responding to the objection.
MODEL: Count indices from zero within the middle group only. Contrast restarting at the error with returning to the group’s beginning.
-/
namespace Talmud.MiddleRestart
open Catalog

def test (v : Person) (error noticed : Nat) := if v=«rav-huna» then noticed+1 else noticed-error+1

def attribution7 : List String := ["ורב", "אסי", "אמר", "אמצעיות", "אין", "להן", "סדר"]
def attribution8 : List String := ["מתיב", "רב", "ששת", "מהיכן", "הוא", "חוזר", "מתחלת", "הברכה", "שטעה", "זה", "תיובתא", "דרב", "הונא"]

def participant (p : Person) : Bool :=
  if p = «rav-assi» then decide ((attribution7.drop 0).take 2 = ["ורב", "אסי"]) else
  if p = «rav-sheshet» then decide ((attribution8.drop 1).take 2 = ["רב", "ששת"]) else
  false

theorem cost (e n : Nat) (h : e≤n) :
    (participant «rav-assi» = true ∧
     participant «rav-sheshet» = true) ∧
    (test «rav-huna» e n-(n-e+1)=e) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem twice (e n : Nat) (h : e≤n) :
    (participant «rav-assi» = true ∧
     participant «rav-sheshet» = true) ∧
    (test «rav-huna» e n≥2*(n-e+1) ↔ n<2*e) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.MiddleRestart
