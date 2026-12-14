import VerifiedTalmud.Catalog
/-! 17a:2. Count merits and sins in the same unit. Tipping toward kindness is modeled by deciding a tie in favor. Only a strict excess of sins remains. -/
namespace Talmud.ScaleTippedToKindness
open Catalog

def words : List String := ["ב\"ה", "אומרים", "ורב", "חסד", "מטה", "כלפי", "חסד", "ועליהם", "אמר", "דוד", "(תהלים", "קטז,", "א)", "אהבתי", "כי", "ישמע", "ה'", "את", "קולי", "ועליהם", "אמר", "דוד", "כל", "הפרשה", "כולה", "דלותי", "ולי", "יהושיע"]

def acquitted (merits sins : Nat) := sins ≤ merits

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 9).take 1 = ["דוד"]) else
  false

theorem textualCase (m s : Nat) :
    (inPassage «king-david» = true ∧
     (words.drop 4).take 3 = ["מטה", "כלפי", "חסד"]) ∧
    (m = s → acquitted m s) := by
  refine ⟨by decide, ?_⟩
  unfold acquitted
  omega

theorem consequence (m s : Nat) :
    (inPassage «king-david» = true ∧
     (words.drop 19).take 6 = ["ועליהם", "אמר", "דוד", "כל", "הפרשה", "כולה"]) ∧
    (¬ acquitted m s ↔ m < s) := by
  refine ⟨by decide, ?_⟩
  unfold acquitted
  omega

end Talmud.ScaleTippedToKindness
