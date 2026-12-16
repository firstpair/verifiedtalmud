import VerifiedTalmud.Catalog
/-! 30b:22. Use ordinal scores only to express the reported strict preference. This describes behavior and imposes no different legal ranks on the parents. Adding the same amount to each score preserves the direction. The fragment ends before the reason is given. -/
namespace Talmud.RebbisComparisonOfParentalHonor
open Catalog

def words : List String := ["תניא", "רבי", "אומר", "גלוי", "וידוע", "לפני", "מי", "שאמר", "והיה", "העולם", "שבן", "מכבד", "את", "אמו", "יותר", "מאביו", "מפני"]

abbrev greater118 (mother father : Nat) := father < mother

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 1 = ["רבי"]) else
  false

theorem textualCase (m f : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 3 = ["תניא", "רבי", "אומר"] ∧
     (words.drop 10).take 6 = ["שבן", "מכבד", "את", "אמו", "יותר", "מאביו"]) ∧
    (greater118 m f → m ≠ f ∧ ¬ greater118 f m) := by
  refine ⟨by decide, ?_⟩
  unfold greater118
  omega

theorem consequence (m f k : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 12).take 4 = ["את", "אמו", "יותר", "מאביו"]) ∧
    (greater118 (m + k) (f + k) ↔ greater118 m f) := by
  refine ⟨by decide, ?_⟩
  unfold greater118
  omega

end Talmud.RebbisComparisonOfParentalHonor
