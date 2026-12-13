import VerifiedTalmud.Catalog
/-! 81a:4. Rabbi Yoḥanan speaks of the bird feeling the stone. At the ten-zuz weight given next, satisfying both descriptions depends only on the practical test. Even granting the practical test, a stone below the reported measure needs at least the difference in weight to meet both descriptions. -/
namespace Talmud.AStoneFeltByTheBird
open Catalog

def words : List String := ["צרור", "או", "אבן", "כדי", "לזרוק", "בעוף", "רבי", "אלעזר", "כו':", "אמר", "רבי", "יעקב", "אמר", "רבי", "יוחנן", "והוא", "שמרגשת", "בה", "וכמה", "שיעורו", "תניא", "רבי", "אלעזר", "בן", "יעקב", "אומר", "משקל", "עשרה", "זוז:"]

def meetsWeight (weight : Nat) := 10 ≤ weight
def bothTests (felt : Bool) (weight : Nat) := felt = true ∧ meetsWeight weight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (felt : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 6 = ["אמר", "רבי", "יוחנן", "והוא", "שמרגשת", "בה"] ∧
     (words.drop 26).take 3 = ["משקל", "עשרה", "זוז:"]) ∧
    (bothTests felt 10 ↔ felt = true) := by
  refine ⟨by decide, ?_⟩
  simp [bothTests, meetsWeight]

theorem consequence (w extra : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 5 = ["והוא", "שמרגשת", "בה", "וכמה", "שיעורו"] ∧
     (words.drop 26).take 3 = ["משקל", "עשרה", "זוז:"]) ∧
    (w ≤ 10 → (bothTests true (w + extra) ↔ 10 - w ≤ extra)) := by
  refine ⟨by decide, ?_⟩
  simp only [bothTests, meetsWeight, true_and]; omega

end Talmud.AStoneFeltByTheBird
