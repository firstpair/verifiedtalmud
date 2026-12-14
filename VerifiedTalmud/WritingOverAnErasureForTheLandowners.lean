import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 168b:7–9. The first flag marks a second deed for the same field, the second that it is written over an erasure and so invalid. Rav Safra forbids two deeds for one field, lest the field be repossessed twice; Abaye agrees only to an invalid deed written over an erasure. The first flag marks a real document beneath the erasure, the second that its imprint is visible. A visible imprint of a real document would validate the deed, but Abaye had only letters of the alphabet written and erased, so the deed remains invalid. -/
namespace Talmud.WritingOverAnErasureForTheLandowners
open Catalog

def paragraph7 : List String := ["אמר", "להו", "מאי", "אעביד", "לכו", "דאמר", "רב", "ספרא", "אין", "כותבין", "שני", "שטרות", "על", "שדה", "אחת", "דלמא", "טריף", "והדר", "טריף"]
def paragraph8 : List String := ["הוו", "קא", "טרדי", "ליה", "אמר", "ליה", "לספריה", "זיל", "כתוב", "להו", "הוא", "על", "המחק", "ועדיו", "על", "הנייר", "דפסול"]
def paragraph9 : List String := ["אמר", "ליה", "רב", "אחא", "בר", "מניומי", "לאביי", "ודלמא", "רישומו", "ניכר", "ותניא", "נמחק", "או", "נטשטש", "אם", "רישומו", "ניכר", "כשר", "אמר", "ליה", "מי", "קאמינא", "שטרא", "מעליא", "אל\"ף", "בי\"ת", "בעלמא", "קאמינא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev mayWrite (secondDeed overErasure : Bool) := !secondDeed || overErasure
abbrev validOverErasure (realDocumentBeneath imprintVisible : Bool) := realDocumentBeneath && imprintVisible

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 5).take 3 = ["דאמר", "רב", "ספרא"]) else
  if p = «abaye» then decide ((words.drop 41).take 2 = ["מניומי", "לאביי"]) else
  if p = «rav-aha-b-rav-minyomi» then decide ((words.drop 38).take 4 = ["רב", "אחא", "בר", "מניומי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-aha-b-rav-minyomi» = true ∧
     (words.drop 8).take 7 = ["אין", "כותבין", "שני", "שטרות", "על", "שדה", "אחת"]) ∧
    (mayWrite true false = false ∧ mayWrite false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-aha-b-rav-minyomi» = true ∧
     (words.drop 56).take 4 = ["מי", "קאמינא", "שטרא", "מעליא"]) ∧
    (validOverErasure false i = false ∧ validOverErasure true true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WritingOverAnErasureForTheLandowners
