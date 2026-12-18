import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 84b:12-14. The Gemara asks which cases show that Shmuel’s statement adds something beyond majority, equality and fixed-location reasoning.
MODEL: Formalize redundancy of those three grounds in the initial question only. Leave subsequent distinctions about migration open. This is not a rescue rule.
-/
namespace Talmud.FixedGroupQuestion
open Catalog

def test (v : Person) (favored other : Nat) (fixed : Prop) := v=«shmuel-(amora)» ∧ 0<favored ∧ ¬(other<favored ∨ favored=other ∨ fixed)

def attribution12 : List String := ["אמר", "רב", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל", "לא", "הלכו", "בפקוח", "נפש", "אחר", "הרוב", "היכי", "דמי", "אי", "נימא", "דאיכא", "תשעה", "ישראל", "וכותי", "אחד", "בינייהו", "רובא", "ישראל", "נינהו", "(אלא)", "פלגא", "ופלגא", "ספק", "נפשות", "להקל"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution12.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution12.drop 4).take 2 = ["רב", "יהודה"]) else
  false

theorem distinction (a b : Nat) (f : Prop) :
    (participant «rav-yosef-b-chiyya» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (test «shmuel-(amora)» a b f ↔ 0<a ∧ a<b ∧ ¬f) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem ten (a b : Nat) (h : a+b=10) :
    (participant «rav-yosef-b-chiyya» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (test «shmuel-(amora)» a b False ↔ 1≤a ∧ a≤4) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.FixedGroupQuestion
