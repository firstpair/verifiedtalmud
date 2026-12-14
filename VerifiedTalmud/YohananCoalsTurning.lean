import VerifiedTalmud.Catalog
/-! 57a:1–2. Restrict to Rabbi Yohanan’s two cases under the roasting comparison given by Rava. The flag records whether the described positive case is present. Hold the placement fixed. The two reports disagree in outcome precisely when one includes turning and the other does not. -/
namespace Talmud.YohananCoalsTurning
open Catalog

def paragraph1 : List String := ["אמר", "רבי", "יוחנן", "הניח", "בשר", "על", "גבי", "גחלים", "היפך", "בו", "חייב", "לא", "היפך", "בו", "פטור"]
def paragraph2 : List String := ["אמר", "רבא", "מאי", "חייב", "נמי", "דקאמר", "כמעשה", "צלי", "של", "שבת"]

def words : List String := paragraph1 ++ paragraph2
abbrev coalsCase (placed turned : Bool) := placed && turned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rava» then decide ((words.drop 16).take 1 = ["רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 15 = ["אמר", "רבי", "יוחנן", "הניח", "בשר", "על", "גבי", "גחלים", "היפך", "בו", "חייב", "לא", "היפך", "בו", "פטור"]) ∧
    (coalsCase true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 2 = ["אמר", "רבא"] ∧
     (words.drop 21).take 4 = ["כמעשה", "צלי", "של", "שבת"]) ∧
    (coalsCase true a ≠ coalsCase true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YohananCoalsTurning
