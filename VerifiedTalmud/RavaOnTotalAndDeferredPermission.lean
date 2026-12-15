import VerifiedTalmud.Catalog
/-! 32b:12–13. The first flag marks that we follow Rava’s view, the second that the case is the leper rather than impurity deferred for the community. On the Gemara’s view the leper has total permission, so once permitted he is permitted further, while deferred impurity is not. The flags are as before. Rava says the leper has only specific permission (thumb and toe), whereas impurity is deferred, and one deferral or two makes no difference; so on his view the result is the reverse. -/
namespace Talmud.RavaOnTotalAndDeferredPermission
open Catalog

def paragraph12 : List String := ["ואכתי", "לא", "דמי", "מצורע", "היתירא", "הוא", "הואיל", "ואישתרי", "אישתרי", "טומאה", "דחויה", "היא", "להא", "אידחאי", "להא", "לא", "אידחאי"]
def paragraph13 : List String := ["אמר", "ליה", "רבא", "אדרבה", "איפכא", "מסתברא", "מצורע", "היתירא", "הוא", "להא", "אישתראי", "ולהא", "לא", "אישתראי", "טומאה", "דחויה", "הוא", "מה", "לי", "חד", "דחויא", "מה", "לי", "שתי", "דחיות"]

def words : List String := paragraph12 ++ paragraph13
abbrev extendsFurther (ravasView leper : Bool) : Bool := if ravasView then !leper else leper

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 19).take 1 = ["רבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 6 = ["מצורע", "היתירא", "הוא", "הואיל", "ואישתרי", "אישתרי"]) ∧
    (extendsFurther false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 34).take 8 = ["מה", "לי", "חד", "דחויא", "מה", "לי", "שתי", "דחיות"]) ∧
    (extendsFurther true l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RavaOnTotalAndDeferredPermission
