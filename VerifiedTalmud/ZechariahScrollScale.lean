import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 21a:17-18. Zechariah’s scroll is unfolded to twice its width and both written faces are counted.
MODEL: Count square spans assuming two spans per cubit and one square span per world in this homily. Allow width to vary for the inverse calculation.
-/
namespace Talmud.ZechariahScrollScale
open Catalog

def test (v : Person) (w n : Nat) := v=«zechariah» ∧ (n=2*(20*2)*(2*w*2))

def attribution17 : List String := ["עד", "שבא", "זכריה", "בן", "עדו", "ופירשו", "דכתיב", "(זכריה", "ה,", "ב)", "ויאמר", "אלי", "מה", "אתה", "רואה", "ואומר", "אני", "רואה", "מגילה", "עפה", "ארכה", "עשרים", "באמה", "ורחבה", "עשר", "באמה", "וכי", "פשטת", "לה", "הויא", "לה", "עשרין", "בעשרין", "וכתיב", "היא", "כתובה", "פנים", "ואחור", "וכי", "קלפת", "לה", "כמה", "הויא", "לה", "ארבעין", "בעשרין"]
def attribution18 : List String := ["וכתיב", "(ישעיהו", "מ,", "יב)", "מי", "מדד", "בשעלו", "מים", "ושמים", "בזרת", "תכן", "וגו'", "נמצא", "כל", "העולם", "כולו", "אחד", "משלשת", "אלפים", "ומאתים", "בתורה"]

def participant (p : Person) : Bool :=
  if p = «iddo» then decide ((attribution17.drop 4).take 1 = ["עדו"]) else
  if p = «isaiah» then decide ((attribution18.drop 1).take 1 = ["(ישעיהו"]) else
  false

theorem criterion (w n : Nat) (h : test «zechariah» w n) :
    (participant «iddo» = true ∧
     participant «isaiah» = true) ∧
    ((n=3200 ↔ w=10) ∧ (n<3200 ↔ w<10)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (w n m : Nat) (h : test «zechariah» w n) (k : m=(20*2)*(w*2)) :
    (participant «iddo» = true ∧
     participant «isaiah» = true) ∧
    (n=4*m ∧ n-m=3*m) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ZechariahScrollScale
