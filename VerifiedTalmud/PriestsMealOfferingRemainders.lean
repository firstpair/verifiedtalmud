import VerifiedTalmud.Catalog
/-! 72b:24–26. For them any offering from which a handful is taken has remainders for the priests; the flags mark a priest’s offering and Rabbi Shimon’s view. A handful is taken and burned by itself and the remainders are burned by themselves, so here the remainders are not eaten. רבי שמעון in this mishna is Rabbi Shimon bar Yoḥai. -/
namespace Talmud.PriestsMealOfferingRemainders
open Catalog

def paragraph24 : List String := ["באה", "חיטין", "לא", "קמיבעיא", "לן", "כי", "קא", "מיבעיא", "לן", "באה", "שעורין", "באה", "שעורין", "נמי", "מדנקמצת", "שיריה", "לכהנים"]
def paragraph25 : List String := ["אליבא", "דרבנן", "לא", "קא", "מיבעיא", "לן", "כי", "קא", "מיבעיא", "לן", "אליבא", "דרבי", "שמעון", "דאמר", "איכא", "מנחה", "דמיקמצא", "ולא", "מיתאכלא"]
def paragraph26 : List String := ["דתנן", "רבי", "שמעון", "אומר", "מנחת", "חוטא", "של", "כהנים", "נקמצת", "הקומץ", "קרב", "בעצמו", "והשירים", "קריבין", "בעצמן", "מנלן"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26
abbrev remaindersEaten (priestOwner shimonView : Bool) : Bool := !(priestOwner && shimonView)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 28).take 2 = ["דרבי", "שמעון"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 6 = ["באה", "שעורין", "נמי", "מדנקמצת", "שיריה", "לכהנים"]) ∧
    (remaindersEaten p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 40).take 11 = ["מנחת", "חוטא", "של", "כהנים", "נקמצת", "הקומץ", "קרב", "בעצמו", "והשירים", "קריבין", "בעצמן"]) ∧
    (remaindersEaten true true = false ∧ remaindersEaten false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsMealOfferingRemainders
