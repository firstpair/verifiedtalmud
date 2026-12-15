import VerifiedTalmud.Catalog
/-! 96b:9. Use midday for Eliezer and the substitute’s slaughter for the first view. Compare findings strictly away from either boundary. Restrict to strict before and after cases. A finding after the later event must follow both. -/
namespace Talmud.TheIntervalBetweenNoonAndTheSubstitute
open Catalog

def words : List String := ["כתנאי", "הפסח", "שנמצא", "קודם", "שחיטה", "ירעה", "לאחר", "שחיטה", "יקרב", "ר\"א", "אומר", "קודם", "חצות", "ירעה", "לאחר", "חצות", "יקרב:"]

abbrev offer (cutoff found : Nat) := cutoff < found

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 1 = ["ר\"א"]) else
  false

theorem textualCase (noon slaughter t : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 6 = ["קודם", "שחיטה", "ירעה", "לאחר", "שחיטה", "יקרב"] ∧
     (words.drop 11).take 6 = ["קודם", "חצות", "ירעה", "לאחר", "חצות", "יקרב:"]) ∧
    (noon < slaughter → t ≠ noon → t ≠ slaughter → ((offer noon t ∧ ¬ offer slaughter t) ↔ noon < t ∧ t < slaughter)) := by
  refine ⟨by decide, ?_⟩
  unfold offer; omega

theorem consequence (n s t : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 3 = ["לאחר", "שחיטה", "יקרב"] ∧
     (words.drop 14).take 3 = ["לאחר", "חצות", "יקרב:"]) ∧
    (n < s → t ≠ n → t ≠ s → offer s t → offer n t) := by
  refine ⟨by decide, ?_⟩
  unfold offer; omega

end Talmud.TheIntervalBetweenNoonAndTheSubstitute
