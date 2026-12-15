import VerifiedTalmud.Catalog
/-! 39a:7–8. The flags mark that two verbs are used and that two verbs imply two creators. If they did, Adam, of whom “created” and “formed” are both said, would have two creators. The questioner is the emperor in the English; the Hebrew prints כופר, “heretic”. Within a handbreadth by a handbreadth there are two kinds of opening, ears and eyes, one creation counted per kind; the verse uses a different verb for each. -/
namespace Talmud.MountainsWindAndTheFace
open Catalog

def paragraph7 : List String := ["א\"ל", "כופר", "לרבן", "גמליאל", "מי", "שברא", "הרים", "לא", "ברא", "רוח", "שנאמר", "(עמוס", "ד,", "יג)", "כי", "הנה", "יוצר", "הרים", "ובורא", "רוח", "אלא", "מעתה", "גבי", "אדם", "דכתיב", "ויברא", "וייצר", "הכי", "נמי", "מי", "שברא", "זה", "לא", "ברא", "זה"]
def paragraph8 : List String := ["טפח", "על", "טפח", "יש", "בו", "באדם", "ושני", "נקבים", "יש", "בו", "מי", "שברא", "זה", "לא", "ברא", "זה", "שנאמר", "(תהלים", "צד,", "ט)", "הנוטע", "אוזן", "הלא", "ישמע", "ואם", "יוצר", "עין", "הלא", "יביט", "א\"ל", "אין", "א\"ל", "ובשעת", "מיתה", "כולן", "נתפייסו"]

def words : List String := paragraph7 ++ paragraph8
abbrev twoCreators (twoVerbs verbsImplyTwo : Bool) : Bool := twoVerbs && verbsImplyTwo
abbrev openingKinds (kinds perKind : Nat) : Nat := kinds * perKind

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 2).take 3 = ["לרבן", "גמליאל", "מי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 20).take 7 = ["אלא", "מעתה", "גבי", "אדם", "דכתיב", "ויברא", "וייצר"]) ∧
    (twoCreators true true = true ∧ twoCreators t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (k : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 35).take 10 = ["טפח", "על", "טפח", "יש", "בו", "באדם", "ושני", "נקבים", "יש", "בו"]) ∧
    (openingKinds k 1 = 2 ↔ k = 2) := by
  refine ⟨by decide, ?_⟩
  unfold openingKinds
  omega

end Talmud.MountainsWindAndTheFace
