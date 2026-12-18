import VerifiedTalmud.Catalog
import VerifiedTalmud.ThirdBornCalfInAnotherPlace
/-! 63a:7. Treat the first two cue words as a single designation following the aligned reading. Verify four distinct names against the next paragraph’s name checks. The host is the son of Rav Ika and the local authority is the son of Yaakov. Check both patronymics in their order in 63a:8. -/
namespace Talmud.FourNamesBehindTheHagronyaMnemonic
open Catalog

def words : List String := ["(סימן", "זיל\"א", "להני\"א", "מחלי\"ף", "איק\"א", "ויעק\"ב)"]

def order1649 : List Person := [«rabbi-elazar-of-hagronya»,«rav-abba-b-tachlifa»,«rav-aha-b-rav-iqa»,«rav-aha-b-yaakov»]
abbrev named1649 := Talmud.ThirdBornCalfInAnotherPlace.inPassage
def inPassage (p : Person) : Bool := [«rabbi-elazar-of-hagronya»,«rav-abba-b-tachlifa»,«rav-aha-b-rav-iqa»,«rav-aha-b-yaakov»].contains p

theorem textualCase  :
    (inPassage «rabbi-elazar-of-hagronya» = true ∧
     inPassage «rav-abba-b-tachlifa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 0).take 6 = ["(סימן", "זיל\"א", "להני\"א", "מחלי\"ף", "איק\"א", "ויעק\"ב)"]) ∧
    (words.length = order1649.length + 2 ∧ order1649.Nodup ∧ order1649.all named1649 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-of-hagronya» = true ∧
     inPassage «rav-abba-b-tachlifa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 4).take 2 = ["איק\"א", "ויעק\"ב)"]) ∧
    (order1649.drop 2 = [«rav-aha-b-rav-iqa»,«rav-aha-b-yaakov»] ∧ Talmud.ThirdBornCalfInAnotherPlace.words[13]? = some "איקא" ∧ Talmud.ThirdBornCalfInAnotherPlace.words[18]? = some "יעקב") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourNamesBehindTheHagronyaMnemonic
