import VerifiedTalmud.Catalog
/-! 32b:5. Interpret the added conjunction as requiring a further handbreadth to wave the lulav. Use whole handbreadths throughout. In the aligned explanation compare the spine length with the total length including any projecting leaves. -/
namespace Talmud.ThreeHandbreadthsAndTheAdditionalWavingLength
open Catalog

def words : List String := ["תנן", "לולב", "שיש", "בו", "ג'", "טפחים", "כדי", "לנענע", "בו", "כשר", "אימא", "וכדי", "לנענע", "בו", "כשר", "מר", "כדאית", "ליה", "ומר", "כדאית", "ליה"]

abbrev original (length : Nat) := 3 ≤ length
abbrev amended (length : Nat) := 3 + 1 ≤ length

theorem textualCase (n : Nat) :
    ((words.drop 1).take 9 = ["לולב", "שיש", "בו", "ג'", "טפחים", "כדי", "לנענע", "בו", "כשר"] ∧
     (words.drop 10).take 5 = ["אימא", "וכדי", "לנענע", "בו", "כשר"]) ∧
    ((original n ∧ ¬ amended n) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold original amended
  omega

theorem consequence (s l : Nat) :
    ((words.drop 11).take 10 = ["וכדי", "לנענע", "בו", "כשר", "מר", "כדאית", "ליה", "ומר", "כדאית", "ליה"]) ∧
    ((amended (s + l) ∧ ¬ amended s) ↔ s < 4 ∧ 4 - s ≤ l) := by
  refine ⟨by decide, ?_⟩
  unfold amended
  omega

end Talmud.ThreeHandbreadthsAndTheAdditionalWavingLength
