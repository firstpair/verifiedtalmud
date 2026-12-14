import VerifiedTalmud.Catalog
/-! 13a:12–13. Record the ruling stated after the story of Yosef the priest who followed his teacher to Sidon. Rabbi Yose is taken as Rabbi Yose ben Ḥalafta, the usual referent of the plain name in a baraita. The flag is a placeholder for the case considered. His reply denies any dispute. -/
namespace Talmud.JosephThePriestPrecedent
open Catalog

def paragraph12 : List String := ["א\"ר", "יוסי", "מעשה", "ביוסף", "הכהן", "שהלך", "אחר", "רבו", "לצידן", "ללמוד", "תורה", "ואמר", "רבי", "יוחנן", "הלכה", "כרבי", "יוסי"]
def paragraph13 : List String := ["אלמא", "פליגי", "אמר", "לך", "רבי", "יוחנן", "לעולם", "לא", "פליגי"]

def words : List String := paragraph12 ++ paragraph13
abbrev rulingFollows (p : Person) : Bool := decide (p = «rabbi-yose-b-chalafta»)
abbrev disagree (_onYn : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 15).take 2 = ["כרבי", "יוסי"]) else
  if p = «joseph-the-priest» then decide ((words.drop 3).take 2 = ["ביוסף", "הכהן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «joseph-the-priest» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 6 = ["ואמר", "רבי", "יוחנן", "הלכה", "כרבי", "יוסי"]) ∧
    (rulingFollows «rabbi-yose-b-chalafta» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «joseph-the-priest» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 3 = ["לעולם", "לא", "פליגי"]) ∧
    (disagree a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.JosephThePriestPrecedent
