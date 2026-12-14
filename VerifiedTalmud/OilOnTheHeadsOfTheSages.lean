import VerifiedTalmud.Catalog
/-! 17b:3–4. In Judea it is roasted grain. In Babylonia it is oil poured on the heads of the Sages, as Abaye explains to Rav Pappa. Rabba bar Ulla, in the story, is not linked. The second flag marks a widow. -/
namespace Talmud.OilOnTheHeadsOfTheSages
open Catalog

def paragraph3 : List String := ["רבי", "יוחנן", "בן", "ברוקא", "אומר", "וכו':", "תנא", "ביהודה", "ראיה", "בבבל", "מאי", "אמר", "רב", "דרדוגי", "דמשחא", "ארישא", "דרבנן", "אמר", "ליה", "רב", "פפא", "לאביי", "משחא", "דחפיפותא", "קאמר", "מר", "אמר", "ליה", "יתמא", "לא", "עבדא", "לך", "אמך", "דרדוגי", "משחא", "ארישא", "דרבנן", "בשעת", "מעשה", "כי", "הא", "דההוא", "מרבנן", "דאיעסק", "ליה", "לבריה", "בי", "רבה", "בר", "עולא", "ואמרי", "לה", "רבה", "בר", "עולא", "איעסק", "ליה", "לבריה", "בי", "ההוא", "מרבנן", "ודרדיג", "משחא", "ארישא", "דרבנן", "בשעת", "מעשה"]
def paragraph4 : List String := ["ארמלתא", "מאי", "תאני", "רב", "יוסף", "ארמלתא", "לית", "לה", "כיסני:"]

def words : List String := paragraph3 ++ paragraph4
abbrev virginWeddingProof (inJudea roastedGrain oilOnHeads : Bool) := if inJudea then roastedGrain else oilOnHeads
abbrev grainDistributed (wedding widow : Bool) := wedding && !widow

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "דרדוגי"]) else
  if p = «rav-pappa» then decide ((words.drop 19).take 3 = ["רב", "פפא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 21).take 1 = ["לאביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 69).take 3 = ["תאני", "רב", "יוסף"]) else
  false

theorem textualCase (g o : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 13).take 4 = ["דרדוגי", "דמשחא", "ארישא", "דרבנן"]) ∧
    (virginWeddingProof false g o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases o <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 72).take 3 = ["ארמלתא", "לית", "לה"]) ∧
    (grainDistributed true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OilOnTheHeadsOfTheSages
