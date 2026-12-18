import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 60b:4. Rabbi Yohanan and Rabbi Hanina give five and seven on each sandal in the discussion of ornament.
MODEL: Treat the numbers as inclusive per-sandal upper bounds for the ornamental case. Exclude reinforcement.
-/
namespace Talmud.SandalPairLimits
open Catalog

def test (v : Person) (a b : Nat) := v=«rabbi-yochanan-b-napacha» ∧ a≤5 ∧ b≤5 ∨ v=«rabbi-chanina-b-chama» ∧ a≤7 ∧ b≤7

def attribution4 : List String := ["א\"ר", "יהודה", "אמר", "שמואל", "לא", "שנו", "אלא", "לחזק", "אבל", "לנוי", "מותר", "וכמה", "לנוי", "ר'", "יוחנן", "אמר", "חמש", "בזה", "וחמש", "בזה", "ור'", "חנינא", "אמר", "שבע", "בזה", "ושבע", "בזה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution4.drop 0).take 2 = ["א\"ר", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution4.drop 2).take 2 = ["אמר", "שמואל"]) else
  false

theorem criterion (a b : Nat) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (test «rabbi-chanina-b-chama» a b ∧ ¬test «rabbi-yochanan-b-napacha» a b ↔ 6≤max a b ∧ max a b≤7) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-chanina-b-chama»] at * <;> grind

theorem boundary (a b : Nat) (_q : test «rabbi-chanina-b-chama» a b) (h : a+b=10) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (test «rabbi-yochanan-b-napacha» a b ↔ a=b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-chanina-b-chama»] at * <;> grind

end Talmud.SandalPairLimits
