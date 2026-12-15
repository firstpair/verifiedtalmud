import VerifiedTalmud.Catalog
/-! 16a:18–19. Here the buyer relied on the transaction and there he did not. The first flag says the reliance is the same in both cases, the second that the cases are parallel; Rava denies the first, so the case is not obvious. Rav Yosef held the case obvious, and Abaye answered as Rava had. The first flag says the reliance differs, the second that the case was raised. -/
namespace Talmud.NeedsInsideAndInsideOfInside
open Catalog

def paragraph18 : List String := ["שלחוה", "לקמיה", "דרבי", "אבא", "בר", "זבדא", "אמר", "להו", "זו", "אינה", "צריכה", "לפנים", "אמר", "רבא", "זו", "צריכה", "לפנים", "ולפני", "לפנים", "הכא", "סמכא", "דעתיה", "והכא", "לא", "סמכא", "דעתיה"]
def paragraph19 : List String := ["הוה", "עובדא", "בפומבדיתא", "ואותביה", "אמר", "להו", "רב", "יוסף", "זו", "אינה", "צריכה", "לפנים", "ואמר", "ליה", "אביי", "צריכה", "לפנים", "ולפני", "לפנים", "הכא", "סמכא", "דעתיה", "הכא", "לא", "סמכא", "דעתיה"]

def words : List String := paragraph18 ++ paragraph19
abbrev obvious (sameReliance parallelCase : Bool) : Bool := sameReliance && parallelCase
abbrev needsDeepThought (relianceDiffers caseRaised : Bool) : Bool := relianceDiffers && caseRaised

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 2).take 4 = ["דרבי", "אבא", "בר", "זבדא"]) else
  if p = «rava» then decide ((words.drop 12).take 3 = ["אמר", "רבא", "זו"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 30).take 4 = ["אמר", "להו", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 38).take 3 = ["ואמר", "ליה", "אביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 12 = ["זו", "צריכה", "לפנים", "ולפני", "לפנים", "הכא", "סמכא", "דעתיה", "והכא", "לא", "סמכא", "דעתיה"]) ∧
    (obvious false p = false ∧ obvious true true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 38).take 7 = ["ואמר", "ליה", "אביי", "צריכה", "לפנים", "ולפני", "לפנים"]) ∧
    (needsDeepThought true true = true ∧ needsDeepThought r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NeedsInsideAndInsideOfInside
