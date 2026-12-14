import VerifiedTalmud.Catalog
/-! 68b:2–3. Each opinion is coded by whether it requires ash at the place and whether it requires a sloping place. Rabbi Eliezer ben Yaakov is not linked in Lean because the catalog lists two people of that name. Abaye proposes that the dispute may concern only the slope of the place. -/
namespace Talmud.AshPlaceDispute
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "מאן", "תנא", "דפליג", "עליה", "דר'", "יוסי", "ר'", "אליעזר", "בן", "יעקב", "הוא", "דתניא", "(ויקרא", "ד,", "יב)", "אל", "שפך", "הדשן", "ישרף", "שיהא", "לשם", "דשן", "רבי", "אליעזר", "בן", "יעקב", "אומר", "שיהא", "מקומו", "משופך"]
def paragraph3 : List String := ["אמר", "ליה", "אביי", "ודילמא", "במקומו", "משופך", "הוא", "דפליגי"]

def words : List String := paragraph2 ++ paragraph3
abbrev differ (ashA slopeA ashB slopeB : Bool) := ashA != ashB || slopeA != slopeB

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 1 = ["יוסי"]) else
  if p = «abaye» then decide ((words.drop 34).take 1 = ["אביי"]) else
  false

theorem textualCase (a b s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 3 = ["שיהא", "לשם", "דשן"]) ∧
    (differ a s b s = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases s <;> decide

theorem consequence (x s t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 35).take 5 = ["ודילמא", "במקומו", "משופך", "הוא", "דפליגי"]) ∧
    (differ x s x t = true ↔ s ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases s <;> cases t <;> decide

end Talmud.AshPlaceDispute
