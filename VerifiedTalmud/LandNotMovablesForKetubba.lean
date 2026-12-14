import VerifiedTalmud.Catalog
/-! 51a:7. The flags mark a dispute of Rabbi with a colleague and a stated exception. Rabbi usually prevails against a single colleague, but here the halakha follows Rabbi Shimon ben Elazar. Three: the marriage contract, sustenance and a daughter’s dowry. For all of them she collects from land, not movables. -/
namespace Talmud.LandNotMovablesForKetubba
open Catalog

def words : List String := ["אע\"ג", "דקיימא", "לן", "הלכה", "כרבי", "מחבירו", "הכא", "הלכה", "כרבי", "שמעון", "בן", "אלעזר", "דאמר", "רבא", "הלכתא", "ממקרקעי", "ולא", "ממטלטלי", "בין", "לכתובה", "בין", "למזוני", "בין", "לפרנסה:"]

abbrev followRabbi (againstColleague exception : Bool) := againstColleague && !exception
abbrev purposes (ketubba food livelihood : Nat) : Nat := ketubba + food + livelihood

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 2 = ["כרבי", "מחבירו"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 8).take 4 = ["כרבי", "שמעון", "בן", "אלעזר"]) else
  if p = «rava» then decide ((words.drop 12).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["הכא", "הלכה", "כרבי", "שמעון", "בן", "אלעזר"]) ∧
    (followRabbi true false = true ∧ followRabbi a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 4 = ["בין", "לכתובה", "בין", "למזוני"]) ∧
    (purposes 1 1 1 = 3 ∧ purposes 1 1 n = 2 + n) := by
  refine ⟨by decide, ?_⟩
  unfold purposes
  omega

end Talmud.LandNotMovablesForKetubba
