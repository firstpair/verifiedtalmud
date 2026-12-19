import VerifiedTalmud.Catalog
/-! 38b:3. Indispensable. One place. -/
namespace Talmud.ResidueInOnePlace
open Catalog

def words : List String := ["והאיכא", "שירים", "הפנימים", "דאיכא", "דמ\"ד", "מעכבי", "בחד", "מקום", "קאמרינן:"]

abbrev onePlace4548 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["והאיכא", "שירים", "הפנימים"]) ∧
    (onePlace4548 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["בחד", "מקום", "קאמרינן:"]) ∧
    (onePlace4548 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ResidueInOnePlace
