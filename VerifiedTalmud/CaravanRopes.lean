import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CaravanRopes
open Catalog
set_option autoImplicit false

def area (p : Person) (n a : Nat) := p=«rabbi-yose-b-yehudah» ∧ (1≤n ∧ n≤3 ∧ (a≤2 ∨ n=3 ∧ a≤6))

def attribution26 : List String := ["אמר", "רב", "נחמן", "ואיתימא", "רב", "ביבי", "בר", "אביי", "לא", "נצרכא", "אלא", "ליתן", "להן", "כל", "צרכן:"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution26.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rav-bivi-b-abaye» then decide ((attribution26.drop 4).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  false

theorem third (a : Nat) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-bivi-b-abaye» = true) ∧
    ((area «rabbi-yose-b-yehudah» 3 a ∧ ¬area «rabbi-yose-b-yehudah» 2 a) ↔ 2<a ∧ a≤6) := by
  refine ⟨by decide, ?_⟩
  unfold area at *
  grind

theorem two (a : Nat) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-bivi-b-abaye» = true) ∧
    ((area «rabbi-yose-b-yehudah» 1 a ↔ area «rabbi-yose-b-yehudah» 2 a) ∧ (area «rabbi-yose-b-yehudah» 2 a → area «rabbi-yose-b-yehudah» 3 a)) := by
  refine ⟨by decide, ?_⟩
  unfold area at *
  grind

end Talmud.CaravanRopes
