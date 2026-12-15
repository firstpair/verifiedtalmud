import VerifiedTalmud.Catalog
/-! 4a:17–18. The first flag marks keeping the whole Torah, the second that it was in their power to protest, the third that they protested. Those Rav Yosef reads as fulfilling the Torah from alef to tav could protest and did not, so they were not completely righteous. The flag marks an individual. “A God that has indignation every day” speaks of an individual, who can bear it; “who can stand before His indignation” speaks of the community. -/
namespace Talmud.IndignationForTheIndividualAndTheCommunity
open Catalog

def paragraph17 : List String := ["אבל", "בצדיק", "גמור", "לא", "והכתיב", "(יחזקאל", "ט,", "ו)", "וממקדשי", "תחלו", "ותני", "רב", "יוסף", "אל", "תקרי", "ממקדשי", "אלא", "ממקודשי", "אלו", "בני", "אדם", "שקיימו", "את", "התורה", "מאל\"ף", "ועד", "תי\"ו", "התם", "נמי", "כיון", "שהיה", "בידם", "למחות", "ולא", "מיחו", "הוו", "להו", "כצדיקים", "שאינן", "גמורים"]
def paragraph18 : List String := ["רב", "פפא", "רמי", "כתיב", "(תהלים", "ז,", "יב)", "אל", "זועם", "בכל", "יום", "וכתיב", "(נחום", "א,", "ו)", "לפני", "זעמו", "מי", "יעמוד", "לא", "קשיא", "כאן", "ביחיד", "כאן", "בצבור"]

def words : List String := paragraph17 ++ paragraph18
abbrev completelyRighteous (keptTorah couldProtest protested : Bool) : Bool := keptTorah && (!couldProtest || protested)
abbrev bearable (individual : Bool) : Bool := individual

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 1 = ["יוסף"]) else
  if p = «rav-pappa» then decide ((words.drop 41).take 1 = ["פפא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 29).take 6 = ["כיון", "שהיה", "בידם", "למחות", "ולא", "מיחו"]) ∧
    (completelyRighteous true true false = false ∧ completelyRighteous true false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 61).take 4 = ["כאן", "ביחיד", "כאן", "בצבור"]) ∧
    (bearable true = true ∧ bearable false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IndignationForTheIndividualAndTheCommunity
