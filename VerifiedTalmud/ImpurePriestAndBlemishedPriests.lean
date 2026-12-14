import VerifiedTalmud.Catalog
/-! 110a:4–5. The first flag marks an impure priest and the second a communal offering, which may be offered in impurity. The first flag marks pure priests and the second blemished ones of that watch, who may eat but not serve. -/
namespace Talmud.ImpurePriestAndBlemishedPriests
open Catalog

def paragraph4 : List String := ["אמר", "רב", "ששת", "אם", "היה", "כהן", "טמא", "בקרבן", "צבור", "נותנה", "לכל", "מי", "שירצה", "ועבודתה", "ועורה", "לאנשי", "משמר", "היכי", "דמי", "אי", "דאיכא", "טהורים", "טמאים", "מי", "מצו", "עבדי", "ואי", "דליכא", "טהורים", "עבודתה", "ועורה", "לאנשי", "משמר", "הא", "טמאים", "נינהו", "ולא", "מצו", "אכלי"]
def paragraph5 : List String := ["אמר", "רבא", "אימא", "לבעלי", "מומין", "טהורין", "שבאותו", "משמר"]

def words : List String := paragraph4 ++ paragraph5
abbrev appointsAgent (impure publicOffering : Bool) := impure && publicOffering
abbrev hideTo (pure blemished : Bool) := pure && blemished

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 2 = ["רב", "ששת"]) else
  if p = «rava» then decide ((words.drop 40).take 1 = ["רבא"]) else
  false

theorem textualCase (i p : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 14 = ["אם", "היה", "כהן", "טמא", "בקרבן", "צבור", "נותנה", "לכל", "מי", "שירצה", "ועבודתה", "ועורה", "לאנשי", "משמר"]) ∧
    (appointsAgent i p = true ↔ i = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

theorem consequence (p b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 41).take 6 = ["אימא", "לבעלי", "מומין", "טהורין", "שבאותו", "משמר"]) ∧
    (hideTo p b = true ↔ p = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.ImpurePriestAndBlemishedPriests
