import VerifiedTalmud.Catalog
/-! 14b:10–11. Code the status of the item that is burned with impure teruma as 0 for pure, 1 for disqualified and 2 for impure. The same coding. The second source, cited by an abbreviation, has a disqualified item. -/
namespace Talmud.MeirDerivationChallenged
open Catalog

def paragraph10 : List String := ["א\"ר", "מאיר", "מדבריהם", "למדנו", "וכו':", "מדבריהם", "דמאן", "אילימא", "מדברי", "ר'", "חנינא", "סגן", "הכהנים", "מי", "דמי", "התם", "טמא", "וטמא", "הכא", "טהור", "וטמא"]
def paragraph11 : List String := ["ואלא", "מדברי", "ר\"ע", "מי", "דמי", "התם", "פסול", "וטמא", "הכא", "טהור", "וטמא"]

def words : List String := paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 1 = ["מאיר"]) else
  if p = «rabbi-hanina-segan-hakohanim» then decide ((words.drop 10).take 3 = ["חנינא", "סגן", "הכהנים"]) else
  false

theorem textualCase (there here : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 15).take 6 = ["התם", "טמא", "וטמא", "הכא", "טהור", "וטמא"]) ∧
    (there = 2 → here = 0 → there ≠ here) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (there here : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 26).take 6 = ["התם", "פסול", "וטמא", "הכא", "טהור", "וטמא"]) ∧
    (there = 1 → here = 0 → there ≠ here ∧ there < 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MeirDerivationChallenged
