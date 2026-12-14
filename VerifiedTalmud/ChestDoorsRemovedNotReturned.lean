import VerifiedTalmud.Catalog
/-! 122b:10–13. True marks a permitted act. The first flag marks a door attached to the ground (the coop), the second returning the door rather than removing it. Vessel doors may be removed but not returned; the coop door neither. The Tanna holds that building and dismantling apply to vessels, so removing is permitted only for doors that had already come off. The first flag marks building in vessels, the second a door already removed. -/
namespace Talmud.ChestDoorsRemovedNotReturned
open Catalog

def paragraph10 : List String := ["ת\"ר", "דלת", "של", "שידה", "ושל", "תיבה", "ושל", "מגדל", "נוטלין", "אבל", "לא", "מחזירין", "ושל", "לול", "של", "תרנגולים", "לא", "נוטלין", "ולא", "מחזירין"]
def paragraph11 : List String := ["בשלמא", "של", "לול", "של", "תרנגולים", "קסבר", "כיון", "דמחברי", "בארעא", "יש", "בנין", "בקרקע", "יש", "סתירה", "בקרקע", "אלא", "של", "שידה", "ושל", "תיבה", "ושל", "מגדל", "מאי", "קסבר"]
def paragraph12 : List String := ["אי", "קסבר", "יש", "בנין", "בכלים", "יש", "סתירה", "בכלים", "ואי", "אין", "סתירה", "בכלים", "אין", "בנין", "בכלים"]
def paragraph13 : List String := ["אמר", "אביי", "לעולם", "קסבר", "יש", "בנין", "בכלים", "ויש", "סתירה", "בכלים", "ושניטלו", "קאמר"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev doorRule (attachedToGround returning : Bool) : Bool := !attachedToGround && !returning
abbrev abayeReading (buildingInVessels alreadyRemoved : Bool) : Bool := !buildingInVessels || alreadyRemoved

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 59).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 11 = ["דלת", "של", "שידה", "ושל", "תיבה", "ושל", "מגדל", "נוטלין", "אבל", "לא", "מחזירין"]) ∧
    (doorRule false false = true ∧ doorRule false true = false ∧ doorRule true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 61).take 10 = ["לעולם", "קסבר", "יש", "בנין", "בכלים", "ויש", "סתירה", "בכלים", "ושניטלו", "קאמר"]) ∧
    (abayeReading true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ChestDoorsRemovedNotReturned
