import VerifiedTalmud.Catalog
/-! 81a:7–8. The first flag marks fenugreek grown for seed, the second fenugreek grown as fodder. Weeds harm seed fenugreek and help the stalks. The Rav Yirmeya who answers is left unnamed: the catalog has no Babylonian Rav Yirmeya. The first flag marks pulling it up by the root, the second cutting the tops. Pulled up, it is for people. -/
namespace Talmud.FenugreekForSeedOrForFodder
open Catalog

def paragraph7 : List String := ["אמר", "רב", "ירמיה", "לא", "קשיא", "כאן", "לזרע", "כאן", "לזירין", "לזרע", "קשו", "לה", "עשבים", "דמכחשי", "לה", "לזירין", "מעלי", "לה", "דכי", "קיימי", "ביני", "עשבים", "מירכבא"]
def paragraph8 : List String := ["איבעית", "אימא", "כאן", "לאדם", "כאן", "לבהמה", "דכיון", "דלבהמה", "הוא", "דזרעה", "עשבים", "נמי", "מיבעי", "לה", "ומנא", "ידעינן", "א\"ר", "פפא", "שאריה", "משארי", "לאדם", "לא", "שאריה", "משארי", "לבהמה:"]

def words : List String := paragraph7 ++ paragraph8
abbrev weedsHarm (forSeed forAnimals : Bool) : Bool := forSeed && !forAnimals
abbrev plantedForHumans (uprooted cutTops : Bool) : Bool := uprooted && !cutTops

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 39).take 2 = ["א\"ר", "פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 5).take 4 = ["כאן", "לזרע", "כאן", "לזירין"]) ∧
    (weedsHarm true false = true ∧ weedsHarm false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 41).take 3 = ["שאריה", "משארי", "לאדם"]) ∧
    (plantedForHumans true false = true ∧ plantedForHumans false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FenugreekForSeedOrForFodder
