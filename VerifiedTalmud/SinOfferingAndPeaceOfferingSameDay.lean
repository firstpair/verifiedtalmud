import VerifiedTalmud.Catalog
/-! 76a:10–13. Days counted: a sin offering lasts one day, peace offerings two. Then purging would not be needed. -/
namespace Talmud.SinOfferingAndPeaceOfferingSameDay
open Catalog

def paragraph10 : List String := ["תינח", "שלמים", "דכיון", "דלשני", "ימים", "מיתאכלי", "מקמי", "דניהוי", "נותר", "קא", "הוי", "גיעול", "אלא", "חטאת", "כיון", "דליום", "ולילה", "מיתאכלא", "כי", "מבשל", "בה", "האידנא", "חטאת", "הוי", "נותר", "כי", "הדר", "מבשל", "בה", "למחר", "או", "שלמים", "או", "חטאת", "קא", "פליט", "נותר", "דחטאת", "דהאידנא", "בחטאת", "ושלמים", "דלמחר"]
def paragraph11 : List String := ["אמרי", "לא", "צריכא", "דכי", "מבשל", "בה", "חטאת", "האידנא", "הדר", "מבשל", "בה", "האידנא", "שלמים"]
def paragraph12 : List String := ["דחטאת", "דלמחר", "ושלמים", "דאתמול", "בהדי", "הדדי", "קא", "שלים", "זמנייהו", "והדר", "מבשל", "שלמים", "דלמחר"]
def paragraph13 : List String := ["א\"ה", "הגעלה", "נמי", "לא", "ליבעי", "קשיא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev expiresTogether2613 (sinDay peaceDay : Nat) : Bool := sinDay + 1 == peaceDay + 2

theorem textualCase  :
    ((words.drop 0).take 6 = ["תינח", "שלמים", "דכיון", "דלשני", "ימים", "מיתאכלי"]) ∧
    (expiresTogether2613 1 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 68).take 6 = ["א\"ה", "הגעלה", "נמי", "לא", "ליבעי", "קשיא"]) ∧
    (expiresTogether2613 0 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinOfferingAndPeaceOfferingSameDay
