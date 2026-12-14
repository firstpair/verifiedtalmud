import VerifiedTalmud.Catalog
/-! 66b:14–16. The first flag marks a resident who forgot; the second would mark renunciation from one courtyard to another, which the Gemara rules out (אין בטול רשות מחצר לחצר). The first flag marks renunciation to the inner residents; the second marks that the outer courtyard, which passes through, still forbids them, as the Gemara says (איכא חיצונה דאסרה עלייהו). -/
namespace Talmud.ForgottenEruvBetweenTwoCourtyards
open Catalog

def paragraph14 : List String := ["נתנו", "עירובן", "בחיצונה", "ושכח", "אחד", "בין", "מן", "הפנימית", "ובין", "מן", "החיצונה", "ולא", "עירב", "שתיהן", "אסורות", "האי", "בר", "פנימית", "למאן", "ניבטיל", "ליבטיל", "לבני", "פנימית", "ליתא", "לערובייהו", "גבייהו", "ליבטיל", "לבני", "חיצונה", "אין", "בטול", "רשות", "מחצר", "לחצר"]
def paragraph15 : List String := ["האי", "בר", "חיצונה", "למאן", "נבטיל", "ליבטיל", "לבני", "חיצונה", "איכא", "פנימית", "דאסרה", "עלייהו", "ליבטיל", "לבני", "פנימית", "אין", "ביטול", "רשות", "מחצר", "לחצר"]
def paragraph16 : List String := ["נתנו", "עירובן", "בפנימית", "ושכח", "אחד", "מן", "הפנימית", "ולא", "עירב", "שתיהן", "אסורות", "האי", "בר", "פנימית", "למאן", "נבטיל", "ליבטיל", "לבני", "הפנימית", "איכא", "חיצונה", "דאסרה", "עלייהו", "ליבטיל", "לבני", "חיצונה", "אין", "ביטול", "רשות", "מחצר", "לחצר"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev courtyardsForbidden (oneForgot renounceAcross : Bool) := oneForgot && !renounceAcross
abbrev renouncingToInnerHelps (toInner outerStillForbids : Bool) := toInner && !outerStillForbids

theorem textualCase (r : Bool) :
    ((words.drop 0).take 15 = ["נתנו", "עירובן", "בחיצונה", "ושכח", "אחד", "בין", "מן", "הפנימית", "ובין", "מן", "החיצונה", "ולא", "עירב", "שתיהן", "אסורות"]) ∧
    (courtyardsForbidden true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    ((words.drop 54).take 11 = ["נתנו", "עירובן", "בפנימית", "ושכח", "אחד", "מן", "הפנימית", "ולא", "עירב", "שתיהן", "אסורות"]) ∧
    (renouncingToInnerHelps t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ForgottenEruvBetweenTwoCourtyards
