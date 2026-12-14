import VerifiedTalmud.Catalog
/-! 15a:8–9. Solid shafts are fit, hollow ones (receptacles) unfit, and Rav issued no decree against solid shafts because of hollow ones. The flags mark a vessel, a resemblance to a vessel, and a decree. On Rav’s view the dispute concerns the decree of the roof: wide boards are unfit only under that decree. -/
namespace Talmud.ConvexAndConcaveArrowShafts
open Catalog

def paragraph8 : List String := ["ולר\"י", "אמר", "רב", "דאמר", "סככה", "בחיצין", "זכרים", "כשרה", "בנקבות", "פסולה", "ולא", "גזר", "זכרים", "אטו", "נקבות", "הכא", "נמי", "לא", "נגזר", "נסרים", "משופין", "אטו", "כלים"]
def paragraph9 : List String := ["אלא", "על", "כרחך", "רישא", "פליגי", "בגזרת", "תקרה", "וסיפא", "פליגי", "בגזרת", "תקרה", "ואפליגי", "בתרתי", "זימני", "ל\"ל"]

def words : List String := paragraph8 ++ paragraph9
abbrev fitCovering (isVessel resemblesVessel decree : Bool) : Bool := !isVessel && !(decree && resemblesVessel)
abbrev fitBoards (wide decreeOfRoof : Bool) : Bool := !(wide && decreeOfRoof)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["רב"]) else
  false

theorem textualCase (r d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 4).take 6 = ["סככה", "בחיצין", "זכרים", "כשרה", "בנקבות", "פסולה"]) ∧
    (fitCovering false r false = true ∧ fitCovering true r d = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

theorem consequence (d w : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 26).take 4 = ["רישא", "פליגי", "בגזרת", "תקרה"]) ∧
    (fitBoards true true = false ∧ fitBoards false d = true ∧ fitBoards w false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

end Talmud.ConvexAndConcaveArrowShafts
