import VerifiedTalmud.Catalog
/-! 8a:8–9. The flags mark the possessive form and a sin offering. The extra possessive teaches that the sin offering must be for its own sake. The bracketed patronymic בריה דר״י identifies him. The flags are as before. By the same reasoning “his burnt offering” would teach something, but the rule as stated yields nothing for a burnt offering, which is Ravina’s difficulty. -/
namespace Talmud.HisSinOfferingAndHisBurntOffering
open Catalog

def paragraph8 : List String := ["אמר", "רב", "הונא", "[בריה", "דר\"י]", "חטאת", "חטאתו"]
def paragraph9 : List String := ["מתקיף", "לה", "רבינא", "אלא", "מעתה", "עולת", "עולתו", "מאי", "דרשת", "ביה"]

def words : List String := paragraph8 ++ paragraph9
abbrev mustBeForItsSake (possessive isSinOffering : Bool) : Bool := possessive && isSinOffering

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 0).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «ravina-(i)» then decide ((words.drop 7).take 3 = ["מתקיף", "לה", "רבינא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 2 = ["חטאת", "חטאתו"]) ∧
    (mustBeForItsSake true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 10).take 7 = ["אלא", "מעתה", "עולת", "עולתו", "מאי", "דרשת", "ביה"]) ∧
    (mustBeForItsSake p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HisSinOfferingAndHisBurntOffering
