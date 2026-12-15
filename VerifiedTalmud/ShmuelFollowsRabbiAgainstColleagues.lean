import VerifiedTalmud.Catalog
/-! 27a:10. Against one colleague but not against several; the flags mark several colleagues and this special case. Here he follows him even against colleagues, and he reversed the teaching so that the Rabbis would stand for the prohibition. -/
namespace Talmud.ShmuelFollowsRabbiAgainstColleagues
open Catalog

def words : List String := ["ואב\"א", "בעלמא", "קסבר", "שמואל", "הלכה", "כרבי", "מחבירו", "ולא", "מחביריו", "ובהא", "אפי'", "מחביריו", "וסבר", "אתנייה", "איפכא", "כי", "היכי", "דניקום", "רבנן", "לאיסורא:"]

abbrev followsRabbi (againstColleagues thisCase : Bool) : Bool := !againstColleagues || thisCase

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 2 = ["קסבר", "שמואל"]) else
  if p = «rabi» then decide ((words.drop 5).take 1 = ["כרבי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 5 = ["הלכה", "כרבי", "מחבירו", "ולא", "מחביריו"]) ∧
    (followsRabbi false t = true ∧ followsRabbi true false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 12).take 3 = ["וסבר", "אתנייה", "איפכא"]) ∧
    (followsRabbi c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ShmuelFollowsRabbiAgainstColleagues
