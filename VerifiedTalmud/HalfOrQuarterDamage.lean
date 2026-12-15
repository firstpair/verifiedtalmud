import VerifiedTalmud.Catalog
/-! 53b:1–2. Damage of 100: Abaye says half damage, 50; Ravina says a quarter, 25. First flag: Ravina’s view; second: the ordinary ox is innocuous. Both speak of an innocuous ox; Ravina follows Rabbi Natan and Abaye the Rabbis (per the English); Rabbi Natan is not modelled. -/
namespace Talmud.HalfOrQuarterDamage
open Catalog

def paragraph1 : List String := ["שור", "ושור", "פסולי", "המוקדשין", "שנגחו", "(מאי", "ניהו", "שור", "בכור", "דלא", "פריק", "ליה)", "אביי", "אמר", "משלם", "ח\"נ", "רבינא", "אמר", "משלם", "רביע", "נזק"]
def paragraph2 : List String := ["הא", "והא", "בתם", "הא", "כרבנן", "והא", "כרבי", "נתן"]

def words : List String := paragraph1 ++ paragraph2
abbrev pays (damage : Nat) (ravinaView : Bool) : Nat := if ravinaView then damage / 4 else damage / 2
abbrev followsNatan (ravinaView : Bool) (innocuous : Bool) : Bool := ravinaView && innocuous

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 12).take 1 = ["אביי"]) else
  if p = «ravina-(i)» then decide ((words.drop 16).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 12).take 9 = ["אביי", "אמר", "משלם", "ח\"נ", "רבינא", "אמר", "משלם", "רביע", "נזק"]) ∧
    (pays 100 false = 50 ∧ pays 100 true = 25) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 21).take 8 = ["הא", "והא", "בתם", "הא", "כרבנן", "והא", "כרבי", "נתן"]) ∧
    (followsNatan true true = true ∧ followsNatan false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.HalfOrQuarterDamage
