import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LiquidDoubt
open Catalog
set_option autoImplicit false

def liquid (p : Person) (s t : Prop) := p=«rabbi-meir» ∧ s ∧ ¬t ∨ p=«rabbi-yehudah-b-ilai» ∧ s ∧ t

def attribution1 : List String := ["ספק", "משקין", "ליטמא", "טמא", "לטמא", "אחרים", "טהור", "דברי", "ר\"מ", "וכן", "היה", "רבי", "אלעזר", "אומר", "כדבריו", "רבי", "יהודה", "אומר", "לכל", "טמא"]

def participant (p : Person) : Bool :=
  if p = «elazar-pesachim-liquids» then decide ((attribution1.drop 11).take 2 = ["רבי", "אלעזר"]) else
  false

theorem diagnosis (s t : Prop) (x : liquid «rabbi-meir» s t ∨ liquid «rabbi-yehudah-b-ilai» s t) : (participant «elazar-pesachim-liquids» = true) ∧
    (s ∧ (t ↔ liquid «rabbi-yehudah-b-ilai» s t)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold liquid at *
  grind

theorem uniform (s t : Prop) (x : liquid «rabbi-meir» s t ∨ liquid «rabbi-yehudah-b-ilai» s t) : (participant «elazar-pesachim-liquids» = true) ∧
    (((s ↔ t) ↔ liquid «rabbi-yehudah-b-ilai» s t) ∧ (¬t → liquid «rabbi-meir» s t)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold liquid at *
  grind

end Talmud.LiquidDoubt
