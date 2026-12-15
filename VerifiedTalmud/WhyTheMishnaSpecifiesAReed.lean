import VerifiedTalmud.Catalog
/-! 104a:3–4. Fix Rabbi Yohanan’s treatment of interposition for the two proposed coverings on a finger. The first entry records that permission. The second entry records whether the example conveys the text’s additional claim about a reed. -/
namespace Talmud.WhyTheMishnaSpecifiesAReed
open Catalog

def paragraph3 : List String := ["ולרבי", "יוחנן", "אדאשמעינן", "גמי", "לישמעינן", "צלצול", "קטן"]
def paragraph4 : List String := ["מילתא", "אגב", "אורחיה", "קמ\"ל", "דגמי", "מסי:"]

def words : List String := paragraph3 ++ paragraph4
abbrev lessons (reed : Bool) := (true, reed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ולרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["ולרבי", "יוחנן", "אדאשמעינן", "גמי", "לישמעינן", "צלצול", "קטן"]) ∧
    ((lessons false).1 = (lessons true).1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 6 = ["מילתא", "אגב", "אורחיה", "קמ\"ל", "דגמי", "מסי:"]) ∧
    (lessons r = (true,true) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhyTheMishnaSpecifiesAReed
