import VerifiedTalmud.Catalog
/-! 70b:9. Model the proverb’s reversal for the gain alone under a full transfer assumption. Model Rav’s example in two steps, first collection by the king and then distribution. Leave the size of each transfer open. -/
namespace Talmud.ShapurAndTheProverbOnInterest
open Catalog

def words : List String := ["(משלי", "כח,", "ח)", "מרבה", "הונו", "בנשך", "ותרבית", "לחונן", "דלים", "יקבצנו", "מאי", "לחונן", "דלים", "אמר", "רב", "כגון", "שבור", "מלכא"]

abbrev retained (gain taken : Nat) := gain - taken
abbrev treasury (taken distributed : Nat) := taken - distributed

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 14).take 1 = ["רב"]) else
  if p = «king-shapur» then decide ((words.drop 16).take 2 = ["שבור", "מלכא"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rav» = true ∧
     inPassage «king-shapur» = true ∧
     (words.drop 3).take 7 = ["מרבה", "הונו", "בנשך", "ותרבית", "לחונן", "דלים", "יקבצנו"]) ∧
    (retained g g = 0) := by
  refine ⟨by decide, ?_⟩
  simp [retained]

theorem consequence (d t g : Nat) :
    (inPassage «rav» = true ∧
     inPassage «king-shapur» = true ∧
     (words.drop 10).take 8 = ["מאי", "לחונן", "דלים", "אמר", "רב", "כגון", "שבור", "מלכא"]) ∧
    (d ≤ t → t ≤ g → retained g t + treasury t d + d = g) := by
  refine ⟨by decide, ?_⟩
  unfold retained treasury; omega

end Talmud.ShapurAndTheProverbOnInterest
