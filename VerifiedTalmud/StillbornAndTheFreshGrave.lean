import VerifiedTalmud.Catalog
/-! 48a:13–14. The first flag marks that a stillborn was cast into the grave, the second that a stillborn acquires its grave. The baraita forbids the grave once a stillborn was cast in, which holds when stillborns acquire graves. Rabban Shimon ben Gamliel holds that stillborns do not acquire a grave, so on his view the grave stays permitted whatever was cast in. He is taken to be the Tanna Rabban Shimon ben Gamliel of the Mishnah, rabban-shimon-b-gamliel-(ii). -/
namespace Talmud.StillbornAndTheFreshGrave
open Catalog

def paragraph13 : List String := ["ת\"ש", "קבר", "חדש", "מותר", "בהנאה", "הטיל", "בו", "נפל", "אסור", "בהנאה", "הטיל", "אין", "לא", "הטיל", "לא"]
def paragraph14 : List String := ["ה\"ה", "דאע\"ג", "דלא", "הטיל", "ולאפוקי", "מדרבן", "שמעון", "בן", "גמליאל", "דאמר", "אין", "לנפלים", "תפיסת", "הקבר", "קמ\"ל"]

def words : List String := paragraph13 ++ paragraph14
abbrev graveForbidden (stillbornCast stillbornAcquires : Bool) : Bool := stillbornCast && stillbornAcquires

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 20).take 4 = ["מדרבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 5 = ["הטיל", "בו", "נפל", "אסור", "בהנאה"]) ∧
    (graveForbidden true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 25).take 4 = ["אין", "לנפלים", "תפיסת", "הקבר"]) ∧
    (graveForbidden c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.StillbornAndTheFreshGrave
