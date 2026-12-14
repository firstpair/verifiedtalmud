import VerifiedTalmud.Catalog
/-! 101a:19–20. The second flag records that the owner later fenced and guarded the field. Once he guards the trees, the planter has the upper hand whatever he said before. -/
namespace Talmud.FencedTreesShowConsent
open Catalog

def paragraph19 : List String := ["והא", "דרב", "לאו", "בפירוש", "איתמר", "אלא", "מכללא", "איתמר", "דההוא", "דאתא", "לקמיה", "דרב", "א\"ל", "זיל", "שום", "ליה", "א\"ל", "לא", "בעינא", "א\"ל", "זיל", "שום", "ליה", "וידו", "על", "התחתונה", "א\"ל", "לא", "בעינא"]
def paragraph20 : List String := ["לסוף", "חזייה", "דגדרה", "וקא", "מנטר", "לה", "א\"ל", "גלית", "אדעתיך", "דניחא", "לך", "זיל", "שום", "ליה", "וידו", "על", "העליונה"]

def words : List String := paragraph19 ++ paragraph20
abbrev planterUpperHand (ownerSaidUnwanted ownerGuardsTrees : Bool) := !ownerSaidUnwanted || ownerGuardsTrees

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["דרב"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 20).take 6 = ["זיל", "שום", "ליה", "וידו", "על", "התחתונה"]) ∧
    (planterUpperHand true g = false ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 36).take 4 = ["גלית", "אדעתיך", "דניחא", "לך"]) ∧
    (planterUpperHand u true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.FencedTreesShowConsent
