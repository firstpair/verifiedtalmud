import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FourthReader
open Catalog

/- SOURCE: Megillah 29b:25–27.
MODELING: Compare Nappaha's allocation with the explanation for the Haifa reading that the fourth reader alone comes because of New Moon. The ordinary Hanukkah count is three. -/

def frequency (p : Person) (moon : Nat) (lights : Nat) := p=«rabbi-yitzhak-nappaha» ∧ moon=3 ∧ lights=1

def cause (moon : Nat) (lights : Nat) (ordinary : Nat) := moon=1 ∧ lights=ordinary

def attribution27 : List String := ["א\"ר", "אבין", "כוותיה", "דרב", "דימי", "מסתברא", "מי", "גרם", "לרביעי", "שיבא", "ר\"ח", "הלכך", "רביעי", "בר\"ח", "בעי", "מיקרי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((attribution27.drop 0).take 3 = ["א\"ר", "אבין", "כוותיה"]) else
  false

theorem totalDoesNotDecide (moon : Nat) (lights : Nat) (ordinary : Nat) : (participant «rabbi-avin-(ravin)» = true) ∧
    (ordinary=3 → (frequency «rabbi-yitzhak-nappaha» moon lights ∨ cause moon lights ordinary) → moon+lights=4 ∧ (moon>lights ↔ frequency «rabbi-yitzhak-nappaha» moon lights)) := by
  refine ⟨by decide, ?_⟩
  unfold frequency cause at *
  grind

theorem ordinaryReadersPreserved (moon : Nat) (lights : Nat) (ordinary : Nat) : (participant «rabbi-avin-(ravin)» = true) ∧
    (ordinary=3 → lights=ordinary → moon+lights=4 → cause moon lights ordinary ∧ ¬frequency «rabbi-yitzhak-nappaha» moon lights) := by
  refine ⟨by decide, ?_⟩
  unfold frequency cause at *
  grind

end Talmud.FourthReader
