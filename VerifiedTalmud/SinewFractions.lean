import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SinewFractions
open Catalog
set_option autoImplicit false

def majority (p : Person) (a b c u v w : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (u<2*a ∧ v<2*b ∧ w<2*c ∧ a≤u ∧ b≤v ∧ c≤w)

def attribution4 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "צומת", "הגידין", "שאמרו", "ברובו", "מאי", "רובו", "רוב", "אחד", "מהן", "כי", "אמריתה", "קמיה", "דשמואל", "אמר", "לי", "מכדי", "תלתא", "הוו", "כי", "מיפסיק", "חד", "מינייהו", "לגמרי", "הא", "איכא", "תרי"]
def attribution5 : List String := ["טעמא", "דאיכא", "תרי", "הא", "ליכא", "תרי", "לא", "ופליגא", "דרבנאי", "דאמר", "רבנאי", "אמר", "שמואל", "צומת", "הגידים", "אפי'", "לא", "נשתייר", "בה", "אלא", "כחוט", "הסרבל", "כשרה"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution4.drop 3).take 3 = ["אמר", "רב", "צומת"]) else
  if p = «shmuel-(amora)» then decide ((attribution4.drop 17).take 1 = ["דשמואל"]) else
  if p = «ravnai» then decide ((attribution5.drop 9).take 2 = ["דאמר", "רבנאי"]) else
  false

theorem aggregate (a b c u v w : Nat) (x : majority «rav-yehudah-b-yechezkel» a b c u v w) : (participant «rav» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «ravnai» = true) ∧
    (u+v+w+3≤2*(a+b+c)) := by
  refine ⟨by decide, ?_⟩
  unfold majority at *
  grind

theorem converse (n : Nat) (h : 0<n) : (participant «rav» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «ravnai» = true) ∧
    (¬majority «rav-yehudah-b-yechezkel» n n 0 n n n ∧ 3*n<2*(n+n+0)) := by
  refine ⟨by decide, ?_⟩
  unfold majority at *
  grind

end Talmud.SinewFractions
