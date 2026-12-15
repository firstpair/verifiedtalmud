import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 9b:9. In this version of Rav’s report from Mavog, a change requires an eligible target distinct from the owner. Assume Nahshon is deceased and no other defect is at issue. Use the stated exclusion of the dead from atonement. -/
namespace Talmud.MavogsVersionAboutNahshon
open Catalog

def words : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "אמר", "רב", "משמיה", "דמבוג", "חטאת", "ששחטה", "על", "מנת", "שיתכפר", "בה", "נחשון", "כשירה", "אין", "כפרה", "למתים"]

abbrev effectiveChange (eligible : Person → Prop) (owner target : Person) := eligible target ∧ target ≠ owner

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 1 = ["רב"]) else
  if p = «mavog» then decide ((words.drop 8).take 1 = ["דמבוג"]) else
  if p = «nachshon-ben-aminadav» then decide ((words.drop 15).take 1 = ["נחשון"]) else
  false

theorem textualCase (eligible : Person → Prop) (owner : Person) (h : ¬ eligible «nachshon-ben-aminadav») :
    (inPassage «rav» = true ∧
     inPassage «mavog» = true ∧
     inPassage «nachshon-ben-aminadav» = true ∧
     (words.drop 5).take 4 = ["אמר", "רב", "משמיה", "דמבוג"] ∧
     (words.drop 11).take 5 = ["על", "מנת", "שיתכפר", "בה", "נחשון"]) ∧
    (¬ effectiveChange eligible owner «nachshon-ben-aminadav») := by
  refine ⟨by decide, ?_⟩
  exact fun change => h change.1

theorem consequence (dead eligible : Person → Prop) (owner : Person) (fit : Prop) (d : dead «nachshon-ben-aminadav») (rule : ∀ p, dead p → ¬ eligible p) (ok : ¬ effectiveChange eligible owner «nachshon-ben-aminadav» → fit) :
    (inPassage «rav» = true ∧
     inPassage «mavog» = true ∧
     inPassage «nachshon-ben-aminadav» = true ∧
     (words.drop 16).take 4 = ["כשירה", "אין", "כפרה", "למתים"]) ∧
    (fit) := by
  refine ⟨by decide, ?_⟩
  exact ok (fun change => rule _ d change.1)

end Talmud.MavogsVersionAboutNahshon
