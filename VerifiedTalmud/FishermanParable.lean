import VerifiedTalmud.Catalog
/-! 42a:1–2. He takes large and small alike. In the version reported in Rava’s name he throws them back once he finds large ones. -/
namespace Talmud.FishermanParable
open Catalog

def paragraph1 : List String := ["משכח", "רברבי", "שקיל", "זוטרי", "שקיל"]
def paragraph2 : List String := ["רב", "טביומי", "משמיה", "דרבא", "אמר", "המית", "אמר", "ליה", "ברישא", "משל", "לצייד", "ששולה", "דגים", "מן", "הים", "משכח", "זוטרי", "שקיל", "משכח", "רברבי", "שדי", "זוטרי", "ושקיל", "רברבי"]

def words : List String := paragraph1 ++ paragraph2
abbrev keepsSmall (secondVersion foundLarge : Bool) := !(secondVersion && foundLarge)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-tavyome» then decide ((words.drop 6).take 1 = ["טביומי"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["דרבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rebbi-tavyome» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["משכח", "רברבי", "שקיל", "זוטרי", "שקיל"]) ∧
    (keepsSmall false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rebbi-tavyome» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 6 = ["משכח", "רברבי", "שדי", "זוטרי", "ושקיל", "רברבי"]) ∧
    (keepsSmall true l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FishermanParable
