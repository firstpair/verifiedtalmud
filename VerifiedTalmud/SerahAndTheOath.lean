import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 13a:14. Serah supplies the location. Moses’ conditional release from the oath is considered at the river before the coffin surfaces. -/
namespace Talmud.SerahAndTheOath
open Catalog

def words : List String := ["ומנין", "היה", "יודע", "משה", "רבינו", "היכן", "יוסף", "קבור", "אמרו", "סרח", "בת", "אשר", "נשתיירה", "מאותו", "הדור", "הלך", "משה", "אצלה", "אמר", "לה", "כלום", "את", "יודעת", "היכן", "יוסף", "קבור", "אמרה", "לו", "ארון", "של", "מתכת", "עשו", "לו", "מצרים", "וקבעוהו", "בנילוס", "הנהר", "כדי", "שיתברכו", "מימיו", "הלך", "משה", "ועמד", "על", "שפת", "נילוס", "אמר", "לו", "יוסף", "יוסף", "הגיע", "העת", "שנשבע", "הקב\"ה", "שאני", "גואל", "אתכם", "והגיעה", "השבועה", "שהשבעת", "את", "ישראל", "אם", "אתה", "מראה", "עצמך", "מוטב", "אם", "לאו", "הרי", "אנו", "מנוקין", "משבועתך", "מיד", "צף", "ארונו", "של", "יוסף"]

def location (informant : Person) := if informant = «serah-the-daughter-of-asher» then some "Nile" else none
def released (appears : Bool) := !appears

def inPassage (p : Person) : Bool :=
  if p = «serah-the-daughter-of-asher» then decide ((words.drop 9).take 3 = ["סרח", "בת", "אשר"]) else
  if p = «moses» then decide ((words.drop 3).take 2 = ["משה", "רבינו"]) else
  if p = «joseph» then decide ((words.drop 6).take 2 = ["יוסף", "קבור"]) else
  false


def participant (p : Person) : Bool :=
  if p = «asher» then decide ((words.drop 10).take 2 = ["בת", "אשר"]) else
  false

theorem conditional (seen : Bool) :
    (participant «asher» = true) ∧
    ((inPassage «serah-the-daughter-of-asher» = true ∧
     inPassage «moses» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 34).take 3 = ["וקבעוהו", "בנילוס", "הנהר"] ∧
     (words.drop 62).take 11 = ["אם", "אתה", "מראה", "עצמך", "מוטב", "אם", "לאו", "הרי", "אנו", "מנוקין", "משבועתך"]) ∧
    (location «serah-the-daughter-of-asher» = some "Nile" ∧ (released seen = true ↔ seen = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases seen <;> decide

theorem event  :
    (participant «asher» = true) ∧
    ((inPassage «serah-the-daughter-of-asher» = true ∧
     inPassage «moses» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 40).take 6 = ["הלך", "משה", "ועמד", "על", "שפת", "נילוס"] ∧
     (words.drop 73).take 5 = ["מיד", "צף", "ארונו", "של", "יוסף"]) ∧
    (location «serah-the-daughter-of-asher» = some "Nile" ∧ released true = false ∧ released false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SerahAndTheOath
