import VerifiedTalmud.Catalog
/-! 16b:10. For a movable object spanning the two sides in the example, take the goad measure as an inclusive threshold in the initially quoted rule. A smaller value fails the stated test. Rabbi Tarfon’s words begin here and challenge the transmission on 17a. This is not attributed to him as a ruling. -/
namespace Talmud.OxGoadAndTheUnfinishedReport
open Catalog

def words : List String := ["ואידך", "מאי", "היא", "דתנן", "כל", "המטלטלי'", "מביאין", "את", "הטומאה", "בעובי", "המרדע", "אמר", "רבי", "טרפון"]

abbrev reported146 (width threshold : Nat) (spans : Bool) := threshold ≤ width ∧ spans = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 12).take 2 = ["רבי", "טרפון"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 6).take 5 = ["מביאין", "את", "הטומאה", "בעובי", "המרדע"]) ∧
    (reported146 t t true) := by
  refine ⟨by decide, ?_⟩
  simp [reported146]

theorem consequence (w t : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 11).take 3 = ["אמר", "רבי", "טרפון"]) ∧
    (w < t → ¬ reported146 w t true) := by
  refine ⟨by decide, ?_⟩
  simp [reported146] <;> omega

end Talmud.OxGoadAndTheUnfinishedReport
