import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 23b:14-17. Rav and Shmuel join Rabbi Yohanan in answering the Sinai objection with a mixed oath.
MODEL: For the already forbidden item compare explicit naming alone to the inclusive solution, where the oath also reaches permitted food. Hold consumption fixed.
-/
namespace Talmud.MixedOathSinai
open Catalog

def test (v w : Person) (r i n : Prop) := v=«rav» ∧ w=«shmuel-(amora)» ∧ (i ∧ (r → n))

def attribution17 : List String := ["רב", "ושמואל", "ורבי", "יוחנן", "דאמרי", "בכולל", "דברים", "המותרין", "עם", "דברים", "האסורין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution17.drop 2).take 3 = ["ורבי", "יוחנן", "דאמרי"]) else
  false

theorem criterion (i n : Prop) :
    (participant «rabbi-yochanan-b-napacha» = true) ∧
    (test «rav» «shmuel-(amora)» False i n ∧ ¬test «rav» «shmuel-(amora)» True i n ↔ i ∧ ¬n) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (r i : Prop) :
    (participant «rabbi-yochanan-b-napacha» = true) ∧
    (test «rav» «shmuel-(amora)» r i True ∧ ¬test «rav» «shmuel-(amora)» r i False ↔ i ∧ r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.MixedOathSinai
