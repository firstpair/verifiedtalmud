import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 91a:10–13. Rav Huna of Sura cites the mishna: a peace offering from yesterday precedes a sin offering of today. Days are counted as numbers (yesterday 0, today 1); an earlier-day peace offering precedes, while one of the same day yields to the sin offering of greater sanctity. The first flag marks that the mishna speaks of a case where both offerings were already slaughtered; the second that the inference from the mishna otherwise holds. If both were slaughtered, the mishna says nothing about the dilemma, so the proof settles it only when that reading is excluded. -/
namespace Talmud.YesterdaysPeaceOfferingFirst
open Catalog

def paragraph10 : List String := ["איבעיא", "להו", "תדיר", "ושאינו", "תדיר", "וקדים", "ושחט", "לשאינו", "תדיר", "מאי", "מי", "אמרינן", "כיון", "דשחטיה", "מקריב", "ליה", "או", "דלמא", "יהיב", "לאחר", "דממרס", "בדמו", "עד", "דמקריב", "ליה", "לתדיר", "והדר", "מקריב", "לשאינו", "תדיר"]
def paragraph11 : List String := ["אמר", "רב", "הונא", "מסורא", "ת\"ש", "שלמים", "של", "אמש", "חטאת", "ואשם", "של", "יום", "של", "אמש", "קודם", "לשל", "יום", "הא", "דיום", "דומיא", "דאמש"]
def paragraph12 : List String := ["וה\"ד", "דקדים", "שחטיה", "לשלמים", "חטאת", "ואשם", "קדמי"]
def paragraph13 : List String := ["דלמא", "שלמים", "דאמש", "וחטאת", "ואשם", "דיום", "היכי", "משכחת", "לה", "דשחטינהו", "לתרוייהו", "אבל", "לא", "שחטינהו", "לתרוייהו", "תיבעי", "לך"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev precedes (peaceDay sinDay : Nat) : Bool := decide (peaceDay < sinDay)
abbrev settles (bothSlaughtered : Bool) (inferenceHolds : Bool) : Bool := !bothSlaughtered && inferenceHolds
abbrev proposer : Person := «rav-huna-of-sura»

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-of-sura» then decide ((words.drop 31).take 3 = ["רב", "הונא", "מסורא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-of-sura» = true ∧
     (words.drop 42).take 5 = ["של", "אמש", "קודם", "לשל", "יום"]) ∧
    (proposer = «rav-huna-of-sura» ∧ precedes 0 1 = true ∧ precedes 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rav-huna-of-sura» = true ∧
     (words.drop 67).take 2 = ["דשחטינהו", "לתרוייהו"]) ∧
    (settles true i = false ∧ settles false i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.YesterdaysPeaceOfferingFirst
