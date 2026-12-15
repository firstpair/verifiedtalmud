import VerifiedTalmud.Catalog
/-! 87b:5–6. The first flag marks a wall at least four handbreadths wide, the second Rabbi Yoḥanan’s view. Rav says the air of both domains controls it, so one may not move anything on it even a hair’s breadth. The flags are as before. Rabbi Yoḥanan says the residents of each courtyard may carry up their food from their side and eat there. -/
namespace Talmud.WallNarrowerThanFour
open Catalog

def paragraph5 : List String := ["והוינן", "בה", "אין", "בו", "ארבעה", "מאי", "אמר", "רב", "אויר", "ב'", "רשויות", "שולטת", "בו", "ולא", "יזיז", "בו", "מלא", "נימא"]
def paragraph6 : List String := ["ורבי", "יוחנן", "אמר", "אלו", "מעלין", "מכאן", "ואוכלין", "ואלו", "מעלין", "מכאן", "ואוכלין"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayUseWallTop (fourWide followsYochanan : Bool) : Bool := fourWide || followsYochanan

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["אויר", "ב'", "רשויות", "שולטת", "בו"]) ∧
    (mayUseWallTop false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 4 = ["אלו", "מעלין", "מכאן", "ואוכלין"]) ∧
    (mayUseWallTop w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WallNarrowerThanFour
