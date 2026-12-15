import VerifiedTalmud.Catalog
/-! 12a:20–22. View 0 is Rabbi Shimon, who permits benefit from a firstborn donkey, view 1 Rabbi Yehuda, who forbids it; the flag marks a lamb from disqualified offerings. For Rabbi Shimon the donkey is non-sacred, so no question arises. The flags mark that the donkey is forbidden and that the lamb is already forbidden. A prohibition does not fall on a prohibition, so the donkey’s status cannot pass to a forbidden lamb. -/
namespace Talmud.RedeemingDonkeyWithDisqualifiedOfferings
open Catalog

def paragraph20 : List String := ["איבעיא", "להו", "מהו", "לפדות", "בפסולי", "המוקדשין"]
def paragraph21 : List String := ["אליבא", "דר\"ש", "לא", "תיבעי", "לך", "כיון", "דאמר", "מותר", "בהנאה", "חולין", "הוא", "כי", "תיבעי", "לך", "אליבא", "דרבי", "יהודה", "דאמר", "אסור", "בהנאה"]
def paragraph22 : List String := ["מאי", "כיון", "דאסור", "בהנאה", "אין", "איסור", "חל", "על", "איסור"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev dilemmaArises (view : Nat) (disqualified : Bool) : Bool := decide (view = 1) && disqualified
abbrev transfers (donkeyForbidden lambForbidden : Bool) : Bool := donkeyForbidden && !lambForbidden

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 1 = ["דר\"ש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 5 = ["אליבא", "דר\"ש", "לא", "תיבעי", "לך"]) ∧
    (dilemmaArises 0 d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 5 = ["אין", "איסור", "חל", "על", "איסור"]) ∧
    (transfers f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RedeemingDonkeyWithDisqualifiedOfferings
