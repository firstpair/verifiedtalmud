import VerifiedTalmud.Catalog
/-! 87b:1–2. Limit the comparison to a claim for payment of the marriage contract. Compare the admitted hundred with the claimed two hundred. The arithmetic does not decide the source of the oath. -/
namespace Talmud.HeirsAndTheProposedPartialAdmission
open Catalog

def paragraph1 : List String := ["ר'", "שמעון", "אומר", "כל", "זמן", "שהיא", "תובעת", "כתובתה", "היורשין", "משביעין", "אותה", "ואם", "אינה", "תובעת", "כתובתה", "אין", "היורשין", "משביעין", "אותה:"]
def paragraph2 : List String := ["גמ׳", "סבר", "רמי", "בר", "חמא", "למימר", "שבועה", "דאורייתא", "דקא", "טעין", "מאתים", "וקא", "מודה", "ליה", "במאה", "הויא", "ליה", "הודאה", "במקצת", "הטענה", "וכל", "המודה", "במקצת", "הטענה", "ישבע"]

def words : List String := paragraph1 ++ paragraph2
abbrev heirsDemand (claim : Bool) := claim
abbrev partialAcknowledgment (total admitted : Nat) := 0 < admitted ∧ admitted < total

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["ר'", "שמעון"]) else
  if p = «rami-b-hama» then decide ((words.drop 21).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 3).take 8 = ["כל", "זמן", "שהיא", "תובעת", "כתובתה", "היורשין", "משביעין", "אותה"] ∧
     (words.drop 11).take 8 = ["ואם", "אינה", "תובעת", "כתובתה", "אין", "היורשין", "משביעין", "אותה:"]) ∧
    (heirsDemand c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 20).take 7 = ["סבר", "רמי", "בר", "חמא", "למימר", "שבועה", "דאורייתא"] ∧
     (words.drop 27).take 7 = ["דקא", "טעין", "מאתים", "וקא", "מודה", "ליה", "במאה"]) ∧
    (partialAcknowledgment 200 100 ∧ (partialAcknowledgment (2*n) n ↔ 0 < n)) := by
  refine ⟨by decide, ?_⟩
  unfold partialAcknowledgment; omega

end Talmud.HeirsAndTheProposedPartialAdmission
