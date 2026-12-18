import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 48a:11–12. The first flag marks the perforation; the second marks an organ whose own perforation renders the animal a tereifa. The first flag marks the pierced gallbladder, the second that the liver seals it. -/
namespace Talmud.MishnaListsOnlyTheOrganThatRenders
open Catalog

def paragraph11 : List String := ["מתקיף", "לה", "רב", "עוקבא", "בר", "חמא", "אילו", "אינקיב", "בדופן", "להדה", "מאי", "טרפה", "ליתני", "נקובת", "הדופן"]
def paragraph12 : List String := ["וליטעמיך", "הא", "דאמר", "רב", "יצחק", "בר", "יוסף", "אמר", "רבי", "יוחנן", "מרה", "שניקבה", "וכבד", "סותמתה", "כשרה", "אילו", "אינקיב", "כבד", "להדה", "מאי", "טרפה", "ליתני", "נקובת", "הכבד"]

def words : List String := paragraph11 ++ paragraph12
abbrev listedInMishna (perforated rendersByItself : Bool) := perforated && rendersByItself
abbrev kosherWhenSealed (gallPierced liverSeals : Bool) := !gallPierced || liverSeals

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 18).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 3 = ["רבי", "יוחנן", "מרה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «mar-ukva-b-chama» then decide ((paragraph11.drop 2).take 4 = ["רב", "עוקבא", "בר", "חמא"]) else
  false

theorem textualCase (r : Bool) :
    (participant «mar-ukva-b-chama» = true) ∧
    ((inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 9 = ["אילו", "אינקיב", "בדופן", "להדה", "מאי", "טרפה", "ליתני", "נקובת", "הדופן"]) ∧
    (listedInMishna true r = r)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (l : Bool) :
    (participant «mar-ukva-b-chama» = true) ∧
    ((inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 5 = ["מרה", "שניקבה", "וכבד", "סותמתה", "כשרה"]) ∧
    (kosherWhenSealed true l = l)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MishnaListsOnlyTheOrganThatRenders
