import VerifiedTalmud.Catalog
/-! 17a:6. Measure two pauses in common units, excluding time spent moving. Compare both readings of Rava’s question. Set both durations to zero. Agreement there cannot resolve the aggregation question. -/
namespace Talmud.CombiningSeparateDelaysInTheTemple
open Catalog

def words : List String := ["בעי", "רבא", "שהיות", "מהו", "שיצטרפו", "ותיפשוט", "ליה", "מדידיה", "התם", "בדלא", "שהה"]

abbrev combined (a b threshold : Nat) : Prop := threshold ≤ a+b
abbrev separate (a b threshold : Nat) : Prop := threshold ≤ a ∨ threshold ≤ b

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (a b t : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["בעי", "רבא", "שהיות", "מהו", "שיצטרפו"]) ∧
    ((combined a b t ∧ ¬ separate a b t) ↔ a < t ∧ b < t ∧ t ≤ a+b) := by
  refine ⟨by decide, ?_⟩
  unfold combined separate; omega

theorem consequence (t : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["ותיפשוט", "ליה", "מדידיה", "התם", "בדלא", "שהה"]) ∧
    (combined 0 0 t ↔ separate 0 0 t) := by
  refine ⟨by decide, ?_⟩
  unfold combined separate; omega

end Talmud.CombiningSeparateDelaysInTheTemple
