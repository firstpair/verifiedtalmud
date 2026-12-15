import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19a:4. Order the components as silver and gold. Compare weights alone without assigning monetary prices. Yirmatya’s mother vows the weight of her daughter. Model the metal actually given without assuming the original vow specified it. -/
namespace Talmud.YirmatyasWeightInGold
open Catalog

def words : List String := ["מתני׳", "האומר", "משקלי", "עלי", "נותן", "משקלו", "אם", "כסף", "כסף", "ואם", "זהב", "זהב", "מעשה", "באמה", "של", "ירמטיא", "שאמרה", "משקל", "בתי", "עלי", "ועלתה", "לירושלים", "ושקלה", "משקלה", "זהב"]

abbrev daughter := «yirmatya»
abbrev gift (gold : Bool) (weight : Nat) := if gold then (0,weight) else (weight,0)

def inPassage (p : Person) : Bool :=
  if p = «yirmatya» then decide ((words.drop 15).take 1 = ["ירמטיא"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «yirmatya» = true ∧
     (words.drop 1).take 11 = ["האומר", "משקלי", "עלי", "נותן", "משקלו", "אם", "כסף", "כסף", "ואם", "זהב", "זהב"]) ∧
    (gift true w ≠ gift false w ↔ 0 < w) := by
  refine ⟨by decide, ?_⟩
  simp [gift]
  omega

theorem consequence (child mother : Nat) :
    (inPassage «yirmatya» = true ∧
     (words.drop 12).take 8 = ["מעשה", "באמה", "של", "ירמטיא", "שאמרה", "משקל", "בתי", "עלי"] ∧
     (words.drop 22).take 3 = ["ושקלה", "משקלה", "זהב"]) ∧
    (daughter = «yirmatya» ∧ (gift true child).2 = child ∧ ((gift true child).2 = mother ↔ child = mother)) := by
  refine ⟨by decide, ?_⟩
  simp [gift, daughter]

end Talmud.YirmatyasWeightInGold
