import VerifiedTalmud.Catalog
/-! 103b:4–5. The flags mark the priests receiving the flesh and the offering being a burnt-offering. The altar gets no hides at all, but the priests get some, so they get the hides of all most-sacred offerings whose flesh is theirs. Only for the hide of the burnt-offering, whose flesh goes to the altar; everywhere else the hide follows the flesh. -/
namespace Talmud.HideFollowsTheFlesh
open Catalog

def paragraph4 : List String := ["מזבח", "יוכיח", "שזכה", "בבשר", "ולא", "זכה", "בעור", "מה", "למזבח", "שכן", "לא", "זכה", "במקצת", "תאמר", "בכהנים", "שזכו", "במקצת", "הואיל", "וזכו", "במקצת", "זכו", "בכוליה"]
def paragraph5 : List String := ["רבי", "אומר", "כל", "עצמו", "לא", "הוצרכנו", "אלא", "לעור", "העולה", "בלבד", "שבכל", "מקום", "העור", "מהלך", "אחר", "הבשר"]

def words : List String := paragraph4 ++ paragraph5
abbrev priestsGetHide (fleshToPriests burntOffering : Bool) : Bool := fleshToPriests || burntOffering

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 22).take 4 = ["רבי", "אומר", "כל", "עצמו"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 17).take 5 = ["הואיל", "וזכו", "במקצת", "זכו", "בכוליה"]) ∧
    (priestsGetHide true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 26).take 12 = ["לא", "הוצרכנו", "אלא", "לעור", "העולה", "בלבד", "שבכל", "מקום", "העור", "מהלך", "אחר", "הבשר"]) ∧
    (priestsGetHide f true = true ∧ priestsGetHide f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HideFollowsTheFlesh
