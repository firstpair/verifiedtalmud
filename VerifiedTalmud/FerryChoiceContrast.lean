import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 32a:3. Rav avoids a ferry carrying someone of another nation and Samuel seeks that condition.
MODEL: Compare their reported choices across a collection of ferries. Treat the accounts as personal practices.
-/
namespace Talmud.FerryChoiceContrast
open Catalog

def test (v : Person) (mixed : Nat → Prop) (boat : Nat) := v=«rav» ∧ ¬mixed boat ∨ v=«shmuel-(amora)» ∧ mixed boat

def attribution3 : List String := ["וגברי", "היכא", "מיבדקי", "אמר", "ריש", "לקיש", "בשעה", "שעוברים", "על", "הגשר", "גשר", "ותו", "לא", "אימא", "כעין", "גשר", "רב", "לא", "עבר", "במברא", "דיתיב", "ביה", "עכו\"ם", "אמר", "דילמא", "מיפקיד", "ליה", "דינא", "עליה", "ומתפיסנא", "בהדיה", "שמואל", "לא", "עבר", "אלא", "במברא", "דאית", "ביה", "עכו\"ם", "אמר", "שטנא", "בתרי", "אומי", "לא", "שליט"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((attribution3.drop 4).take 2 = ["ריש", "לקיש"]) else
  if p = «satan» then decide ((attribution3.drop 40).take 1 = ["שטנא"]) else
  false

theorem criterion (m : Nat → Prop) (i : Nat) :
    (participant «rabbi-shimon-b-lakish» = true ∧
     participant «satan» = true) ∧
    (test «rav» m i ↔ ¬test «shmuel-(amora)» m i) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (m : Nat → Prop) (i j : Nat) (_h : test «rav» m i) (_k : test «shmuel-(amora)» m j) :
    (participant «rabbi-shimon-b-lakish» = true ∧
     participant «satan» = true) ∧
    (i≠j ∧ ¬test «rav» m j ∧ ¬test «shmuel-(amora)» m i) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.FerryChoiceContrast
