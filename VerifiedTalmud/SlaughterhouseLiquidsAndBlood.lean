import VerifiedTalmud.Catalog
/-! 16a:16–17. The first flag marks blood poured out like water, the second blood of offerings. Such blood does not make produce susceptible. Rabbi Ḥiyya bar Abba, in Rabbi Yoḥanan’s name, learns from “pour it out like water” that blood poured like water makes it susceptible. -/
namespace Talmud.SlaughterhouseLiquidsAndBlood
open Catalog

def paragraph16 : List String := ["ותלושין", "מי", "מכשירין", "והאמר", "ר'", "יוסי", "בר'", "חנינא", "משקי", "בית", "מטבחיא", "לא", "דיין", "שהן", "דכן", "אלא", "שאין", "מכשירין"]
def paragraph17 : List String := ["תירגמא", "על", "דם", "דאמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "מנין", "לדם", "קדשים", "שאינו", "מכשיר", "שנא'", "(דברים", "יב,", "טז)", "על", "הארץ", "תשפכנו", "כמים", "דם", "שנשפך", "כמים", "מכשיר"]

def words : List String := paragraph16 ++ paragraph17
abbrev makesSusceptible (pouredLikeWater sacrificial : Bool) : Bool := pouredLikeWater && !sacrificial

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 4).take 4 = ["ר'", "יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 22).take 4 = ["ר'", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 2 = ["שאין", "מכשירין"]) ∧
    (makesSusceptible w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 41).take 4 = ["דם", "שנשפך", "כמים", "מכשיר"]) ∧
    (makesSusceptible true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughterhouseLiquidsAndBlood
