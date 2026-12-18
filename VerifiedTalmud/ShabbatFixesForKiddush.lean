import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 105a:2–4. The first flag marks kiddush as opposed to havdala, the second Rav Amram’s report of Rav’s words. The listeners first assumed that havdala is like kiddush. Rav Amram’s report removes that assumption. -/
namespace Talmud.ShabbatFixesForKiddush
open Catalog

def paragraph2 : List String := ["רב", "חנניא", "בר", "שלמיא", "ותלמידי", "דרב", "הוו", "יתבי", "בסעודתא", "וקאי", "עלייהו", "רב", "המנונא", "סבא", "אמרו", "ליה", "זיל", "חזי", "אי", "מקדיש", "יומא", "נפסיק", "וניקבעיה", "לשבתא", "אמר", "להו", "לא", "צריכיתו", "שבתא", "קבעה", "נפשה"]
def paragraph3 : List String := ["דאמר", "רב", "כשם", "שהשבת", "קובעת", "למעשר", "כך", "שבת", "קובעת", "לקידוש"]
def paragraph4 : List String := ["סבור", "מינה", "כי", "היכי", "דקבעה", "לקידוש", "כך", "קבעה", "להבדלה", "אמר", "להו", "רב", "עמרם", "הכי", "אמר", "רב", "לקידוש", "קובעת", "ולא", "להבדלה", "קובעת"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fixes (forKiddush amramReport : Bool) := forKiddush || !amramReport

def inPassage (p : Person) : Bool :=
  if p = «rav-chananiyah-b-shelemya» then decide ((words.drop 1).take 3 = ["חנניא", "בר", "שלמיא"]) else
  if p = «rav» then decide ((words.drop 31).take 2 = ["דאמר", "רב"]) else
  if p = «rav-amram» then decide ((words.drop 53).take 1 = ["עמרם"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-(i)» then decide ((paragraph2.drop 11).take 3 = ["רב", "המנונא", "סבא"]) else
  false

theorem textualCase (r : Bool) :
    (participant «rav-hamnuna-(i)» = true) ∧
    ((inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-amram» = true ∧
     (words.drop 33).take 8 = ["כשם", "שהשבת", "קובעת", "למעשר", "כך", "שבת", "קובעת", "לקידוש"]) ∧
    (fixes true r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (participant «rav-hamnuna-(i)» = true) ∧
    ((inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-amram» = true ∧
     (words.drop 57).take 5 = ["לקידוש", "קובעת", "ולא", "להבדלה", "קובעת"]) ∧
    (fixes false r = false ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShabbatFixesForKiddush
