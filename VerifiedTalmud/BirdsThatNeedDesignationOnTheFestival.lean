import VerifiedTalmud.Catalog
/-! 25a:6–7. The flags mark a domestic animal (geese, chickens, Herodian doves) and that it was designated. Rabbi Shimon ben Elazar rules that domestic ones need no designation; others need it. The flags mark that the birds are in trees and that they were tied or shaken (as designation). In pits, houses, ditches and caves they are permitted; in trees forbidden lest he climb and detach. -/
namespace Talmud.BirdsThatNeedDesignationOnTheFestival
open Catalog

def paragraph6 : List String := ["ומי", "בעיא", "זמון", "והתניא", "אמר", "ר\"ש", "בן", "אלעזר", "מודים", "בית", "שמאי", "ובית", "הלל", "על", "שהזמינן", "בתוך", "הקן", "ומצא", "לפני", "הקן", "שאסורין", "במה", "דברים", "אמורים", "ביוני", "שובך", "ויוני", "עליה", "וצפרים", "שקננו", "בטפיחין", "ובבירה", "אבל", "אווזים", "ותרנגולים", "ויוני", "הרדסיאות", "וחיה", "שקננה", "בפרדס", "מותרין", "ואין", "צריכין", "זמון", "וצפור", "דרור", "צריכה", "לקשר", "בכנפיה", "כדי", "שלא", "תתחלף", "באמה"]
def paragraph7 : List String := ["והמקושרים", "והמנוענעין", "בבורות", "ובבתים", "ובשיחין", "ובמערות", "מותרין", "ובאילנות", "אסורין", "שמא", "יעלה", "ויתלוש", "והמקושרין", "והמנוענעין", "בכל", "מקום", "אסורין", "משום", "גזל"]

def words : List String := paragraph6 ++ paragraph7
abbrev permittedWithoutDesignation (domestic designated : Bool) : Bool := domestic || designated
abbrev tiedBirdAllowed (inTree tiedOrShaken : Bool) : Bool := tiedOrShaken && !inTree

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 5).take 3 = ["ר\"ש", "בן", "אלעזר"]) else
  false

theorem textualCase (d z : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 41).take 3 = ["ואין", "צריכין", "זמון"]) ∧
    (permittedWithoutDesignation d z = false ↔ d = false ∧ z = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases z <;> decide

theorem consequence (t s : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 60).take 5 = ["ובאילנות", "אסורין", "שמא", "יעלה", "ויתלוש"]) ∧
    (tiedBirdAllowed t s = true ↔ t = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.BirdsThatNeedDesignationOnTheFestival
