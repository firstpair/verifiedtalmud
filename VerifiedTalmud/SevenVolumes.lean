import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SevenVolumes
open Catalog
set_option autoImplicit false

def count (p : Person) (n k : Nat) := p=«rabi» ∧ n=4+k ∧ k≥1

def attribution2 : List String := ["כמאן", "אזלא", "הא", "דא\"ר", "שמואל", "בר", "נחמן", "א\"ר", "יונתן", "(משלי", "ט,", "א)", "חצבה", "עמודיה", "שבעה", "אלו", "שבעה", "ספרי", "תורה", "כמאן", "כר'"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((attribution2.drop 4).take 3 = ["שמואל", "בר", "נחמן"]) else
  if p = «rabbi-yonatan-reported-by-shmuel-bar-nahmani» then decide ((attribution2.drop 8).take 1 = ["יונתן"]) else
  false

theorem seven (k : Nat) : (participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true) ∧
    (count «rabi» 7 k ↔ k=3) := by
  refine ⟨by decide, ?_⟩
  unfold count at *
  grind

theorem middle (n l r : Nat) (h : count «rabi» n (l+1+r)) (a : l>0) (b : r>0) : (participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true) ∧
    (n≥7 ∧ (n=7 ↔ l=1 ∧ r=1)) := by
  refine ⟨by decide, ?_⟩
  unfold count at *
  grind

end Talmud.SevenVolumes
