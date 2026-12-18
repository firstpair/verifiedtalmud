import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DrippingFlour
open Catalog
set_option autoImplicit false

def stream (p : Person) (a b g : Nat) := p=«rav-pappa» ∧ a≤g ∧ b≤g

def attribution14 : List String := ["תניא", "רבי", "יוסי", "ברבי", "יהודה", "אומר", "קמח", "שנפל", "לתוכו", "דלף", "אפילו", "כל", "היום", "כולו", "אינו", "בא", "לידי", "חימוץ", "אמר", "רב", "פפא", "והוא", "דעביד", "טיף", "להדי", "טיף"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((attribution14.drop 1).take 4 = ["רבי", "יוסי", "ברבי", "יהודה"]) else
  false

theorem merge (a b g : Nat) : (participant «rabbi-yose-b-yehudah» = true) ∧
    (stream «rav-pappa» a b g ↔ max a b≤g) := by
  refine ⟨by decide, ?_⟩
  unfold stream at *
  grind

theorem extend (a b g k : Nat) (h : stream «rav-pappa» a b g) : (participant «rabbi-yose-b-yehudah» = true) ∧
    (stream «rav-pappa» (a+k) b g ↔ k≤g-a) := by
  refine ⟨by decide, ?_⟩
  unfold stream at *
  grind

end Talmud.DrippingFlour
