import VerifiedTalmud.Catalog
/-! 29b:6–8. Rava’s rule as limited by Rav Huna son of Rav Yehoshua. Rav Huna son of Rav Yehoshua says an unsowable part goes with the land. Rav Beivai bar Abaye objects that it could have been used for animals or for spreading produce. -/
namespace Talmud.QuarterKavLeftUnused
open Catalog

def paragraph6 : List String := ["אמר", "רבא", "אכלה", "כולה", "חוץ", "מבית", "רובע", "קנה", "כולה", "חוץ", "מבית", "רובע"]
def paragraph7 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "ולא", "אמרן", "אלא", "דבר", "זריעה", "היא", "אבל", "לאו", "בר", "זריעה", "היא", "קני", "לה", "אגב", "ארעא"]
def paragraph8 : List String := ["מתקיף", "לה", "רב", "ביבי", "בר", "אביי", "אלא", "מעתה", "צונמא", "במה", "יקנה", "אלא", "באוקומי", "בה", "חיותא", "ומשטחא", "בה", "פירי", "ה\"נ", "איבעי", "ליה", "לאוקומי", "בה", "חיותא", "אי", "נמי", "משטחא", "בה", "פירי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev acquired (used sowable : Bool) := used || !sowable

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 14).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rav-bivi-b-abaye» then decide ((words.drop 36).take 3 = ["ביבי", "בר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 2).take 10 = ["אכלה", "כולה", "חוץ", "מבית", "רובע", "קנה", "כולה", "חוץ", "מבית", "רובע"]) ∧
    (acquired false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 24).take 9 = ["אבל", "לאו", "בר", "זריעה", "היא", "קני", "לה", "אגב", "ארעא"]) ∧
    (acquired false s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.QuarterKavLeftUnused
