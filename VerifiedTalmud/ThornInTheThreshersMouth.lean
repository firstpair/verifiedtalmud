import VerifiedTalmud.Catalog
/-! 90b:5–7. The first flag marks that a person placed the thorn, the second that a thorn is in the mouth. A thorn placed by a person is plain muzzling; the question is only about one that lodged by itself. The first flag marks the cow’s owner, the second that he does it so the cow will eat more of the threshing. The baraita permits it. -/
namespace Talmud.ThornInTheThreshersMouth
open Catalog

def paragraph5 : List String := ["בעי", "רמי", "בר", "חמא", "הושיב", "לה", "קוץ", "בפיה", "מהו", "הושיב", "לה", "חסימה", "מעלייתא", "היא", "אלא", "ישב", "לה", "קוץ", "בפיה", "מהו"]
def paragraph6 : List String := ["הרביץ", "לה", "ארי", "מבחוץ", "מהו", "הרביץ", "לה", "חסימה", "מעלייתא", "היא", "אלא", "רבץ", "לה", "ארי", "מבחוץ", "מהו", "העמיד", "בנה", "מבחוץ", "מהו", "היתה", "צמאה", "למים", "מהו", "פרס", "לה", "קטבליא", "על", "גבי", "דישה", "מהו"]
def paragraph7 : List String := ["פשוט", "מהא", "חדא", "דתניא", "רשאי", "בעל", "פרה", "להרעיב", "פרתו", "כדי", "שתאכל", "מן", "הדישה", "הרבה", "ורשאי", "בעל", "הבית", "להתיר", "פקיע", "עמיר", "לפני", "הבהמה", "כדי", "שלא", "תאכל", "מן", "הדישה", "הרבה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev muzzled (placed thorn : Bool) : Bool := placed && thorn
abbrev mayStarve (owner forEating : Bool) : Bool := owner && forEating

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 9).take 5 = ["הושיב", "לה", "חסימה", "מעלייתא", "היא"]) ∧
    (muzzled p t = true ↔ p = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (o f : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 55).take 5 = ["רשאי", "בעל", "פרה", "להרעיב", "פרתו"]) ∧
    (mayStarve o f = true ↔ o = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

end Talmud.ThornInTheThreshersMouth
