import VerifiedTalmud.Catalog
/-! 4b:3–4. The first flag marks a living owner, the second the view of Rav Pineḥas son of Rav Mari, on which the second distinction fails. Rav Pineḥas has no catalog entry. The verse grants atonement to him and not to another; the first flag marks intent for the owner, the second intent for someone else. -/
namespace Talmud.DeviationOfOwnerAfterDeath
open Catalog

def paragraph3 : List String := ["ולרב", "פנחס", "בריה", "דרב", "מרי", "דאמר", "יש", "שינוי", "בעלים", "לאחר", "מיתה", "תרתי", "מיהא", "איכא", "למיפרך"]
def paragraph4 : List String := ["אלא", "אמר", "רב", "אשי", "אמר", "קרא", "(ויקרא", "א,", "ד)", "ונרצה", "לו", "לכפר", "עליו", "ולא", "על", "חבירו"]

def words : List String := paragraph3 ++ paragraph4
abbrev ownerDeviationApplies (ownerAlive pinchasView : Bool) := ownerAlive || pinchasView
abbrev atones (forOwner forAnother : Bool) := forOwner && !forAnother

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 17).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 5).take 6 = ["דאמר", "יש", "שינוי", "בעלים", "לאחר", "מיתה"]) ∧
    (ownerDeviationApplies false true = true ∧ ownerDeviationApplies false false = false ∧ ownerDeviationApplies true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 24).take 7 = ["ונרצה", "לו", "לכפר", "עליו", "ולא", "על", "חבירו"]) ∧
    (atones true false = true ∧ atones o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.DeviationOfOwnerAfterDeath
