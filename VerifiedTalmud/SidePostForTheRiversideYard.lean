import VerifiedTalmud.Catalog
/-! 24b:7–9. Places: 0 the opening of the vineyard path, 1 the opening to the town. Abaye puts it at the vineyard path. At the vineyard path, people would think a side post permits any vineyard path. Rava puts it at the opening to the town, which misleads no one. -/
namespace Talmud.SidePostForTheRiversideYard
open Catalog

def paragraph7 : List String := ["אלא", "אמר", "אביי", "ליעביד", "לחי", "אפיתחא", "דשביל", "של", "כרמים", "דמגו", "דמהניא", "לשביל", "של", "כרמים", "מהני", "נמי", "לרחבה"]
def paragraph8 : List String := ["אמר", "ליה", "רבא", "יאמרו", "לחי", "מועיל", "לשביל", "של", "כרמים", "דעלמא"]
def paragraph9 : List String := ["אלא", "אמר", "רבא", "עבדינן", "ליה", "לחי", "לפיתחא", "דמתא", "דמגו", "דמהני", "ליה", "לחי", "למתא", "מהני", "נמי", "לרחבה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev sidePostAt (p : Person) : Nat := if p = «abaye» then 0 else if p = «rava» then 1 else 2
abbrev misleads (place : Nat) : Bool := place == 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 19).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 9 = ["אלא", "אמר", "אביי", "ליעביד", "לחי", "אפיתחא", "דשביל", "של", "כרמים"]) ∧
    (sidePostAt «abaye» = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 8 = ["אלא", "אמר", "רבא", "עבדינן", "ליה", "לחי", "לפיתחא", "דמתא"]) ∧
    (misleads (sidePostAt «abaye») = true ∧ misleads (sidePostAt «rava») = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SidePostForTheRiversideYard
