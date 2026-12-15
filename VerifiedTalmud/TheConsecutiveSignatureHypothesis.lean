import VerifiedTalmud.Catalog
/-! 82a:4–5. Model the proposed placement of relatives with positive multiples of three. This tests the hypothetical consecutive rule only. Rabbi Ami permits even a slave to complete the count. Counting a signature here says nothing about its independent evidentiary force. -/
namespace Talmud.TheConsecutiveSignatureHypothesis
open Catalog

def paragraph4 : List String := ["דאי", "סלקא", "דעתך", "בעינן", "רצופין", "לקבע", "ליה", "מקום", "להאי", "קרוב", "בתחילה", "או", "באמצע", "או", "בסוף", "ולכשר", "ביה", "טובא"]
def paragraph5 : List String := ["כי", "אתו", "לקמיה", "דרבי", "אמי", "אמר", "ליה", "צא", "והשלים", "עליו", "עבד", "מן", "השוק:"]

def words : List String := paragraph4 ++ paragraph5
abbrev good (n : Nat) := n % 3 ≠ 0
abbrev enough (a b c : Nat) := (good a ∧ good b) ∨ (good b ∧ good c) ∨ (good a ∧ good c)
abbrev shortfall (folds signatures : Nat) := folds - signatures

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 21).take 2 = ["דרבי", "אמי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 3).take 2 = ["בעינן", "רצופין"] ∧
     (words.drop 15).take 3 = ["ולכשר", "ביה", "טובא"]) ∧
    (enough n (n+1) (n+2) ∧ ¬ enough 3 6 9) := by
  refine ⟨by decide, ?_⟩
  unfold enough good
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 18).take 5 = ["כי", "אתו", "לקמיה", "דרבי", "אמי"] ∧
     (words.drop 25).take 6 = ["צא", "והשלים", "עליו", "עבד", "מן", "השוק:"]) ∧
    (shortfall (n+1) n = 1 ∧ shortfall (n+1) (n+1) = 0) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

end Talmud.TheConsecutiveSignatureHypothesis
