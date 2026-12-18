import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 85b:5-6. Rabbi Yohanan allows resting a burden on a place lacking four by four without exchanging loads across domains.
MODEL: Use integral handbreadths and rectangular supports in the cited biblical-domain case alone.
-/
namespace Talmud.FourSquareResting
open Catalog

def test (v : Person) (e : Prop) (x y : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (¬e ∧ (x<4 ∨ y<4))

def attribution5 : List String := ["א\"ל", "רב", "פפא", "לרבא", "לימא", "שמואל", "לית", "ליה", "דרב", "דימי", "דכי", "אתא", "רב", "דימי", "א\"ר", "יוחנן", "מקום", "שאין", "בו", "ד'", "על", "ד'", "מותר", "לבני", "רה\"ר", "ולבני", "רה\"י", "לכתף", "עליו", "ובלבד", "שלא", "יחליפו"]

def participant (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((attribution5.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((attribution5.drop 3).take 1 = ["לרבא"]) else
  if p = «shmuel-(amora)» then decide ((attribution5.drop 5).take 1 = ["שמואל"]) else
  if p = «rav-dimi» then decide ((attribution5.drop 11).take 3 = ["אתא", "רב", "דימי"]) else
  false

theorem criterion (x y : Nat) (_h : test «rabbi-yochanan-b-napacha» False x y) :
    (participant «rav-pappa» = true ∧
     participant «rava» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-dimi» = true) ∧
    (¬test «rabbi-yochanan-b-napacha» False (x+1) (y+1) ↔ 3≤x ∧ 3≤y) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (x y : Nat) :
    (participant «rav-pappa» = true ∧
     participant «rava» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-dimi» = true) ∧
    (test «rabbi-yochanan-b-napacha» False x y ∧ ¬test «rabbi-yochanan-b-napacha» True x y ↔ x<4 ∨ y<4) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.FourSquareResting
