import VerifiedTalmud.Catalog
/-! 40b:3–4. The flags mark a statement in the future tense, Rabbi’s view, and a deed. Rabbi Yoḥanan says every case speaks of a deed. Without a deed no statement acquires, whatever the tense or the view. -/
namespace Talmud.IWillFreeHimInADeed
open Catalog

def paragraph3 : List String := ["אעשנו", "בן", "חורין", "רבי", "אומר", "קנה", "וחכ\"א", "לא", "קנה", "א\"ר", "יוחנן", "וכולן", "בשטר:"]
def paragraph4 : List String := ["ת\"ר", "האומר", "נתתי", "שדה", "פלונית", "לפלוני", "נתונה", "לפלוני", "הרי", "היא", "שלו", "הרי", "היא", "שלו", "אתננה", "לפלוני", "ר\"מ", "אומר", "קנה", "וחכ\"א", "לא", "קנה", "א\"ר", "יוחנן", "וכולן", "בשטר"]

def words : List String := paragraph3 ++ paragraph4
abbrev acquires (futureTense rebbi withDeed : Bool) := withDeed && (!futureTense || rebbi)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 1 = ["רבי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["אעשנו", "בן", "חורין", "רבי", "אומר", "קנה"]) ∧
    (acquires true r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 2 = ["אתננה", "לפלוני"] ∧
     (words.drop 37).take 2 = ["וכולן", "בשטר"]) ∧
    (acquires f r false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

end Talmud.IWillFreeHimInADeed
