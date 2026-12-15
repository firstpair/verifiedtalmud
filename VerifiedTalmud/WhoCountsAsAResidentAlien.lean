import VerifiedTalmud.Catalog
/-! 64b:7–8. The flag is Rabbi Meir’s view, the number the commandments accepted. For him renouncing idol worship before three ḥaverim suffices. ר״מ is Rabbi Meir. He must accept all seven commandments of the descendants of Noah. -/
namespace Talmud.WhoCountsAsAResidentAlien
open Catalog

def paragraph7 : List String := ["מיתיבי", "איזהו", "גר", "תושב", "כל", "שקיבל", "עליו", "בפני", "ג'", "חברים", "שלא", "לעבוד", "עבודת", "כוכבים", "דברי", "ר\"מ"]
def paragraph8 : List String := ["וחכ\"א", "כל", "שקיבל", "עליו", "שבע", "מצות", "שקבלו", "עליהם", "בני", "נח"]

def words : List String := paragraph7 ++ paragraph8
abbrev residentAlien (meirView : Bool) (accepted : Nat) : Bool := if meirView then decide (accepted ≥ 1) else decide (accepted ≥ 7)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 15).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 7 = ["בפני", "ג'", "חברים", "שלא", "לעבוד", "עבודת", "כוכבים"]) ∧
    (residentAlien true 1 = true ∧ residentAlien false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 6 = ["שבע", "מצות", "שקבלו", "עליהם", "בני", "נח"]) ∧
    (residentAlien false 7 = true ∧ residentAlien false 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoCountsAsAResidentAlien
