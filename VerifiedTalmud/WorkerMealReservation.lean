import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 83a:13-14. Rabbi Yohanan ben Matya urges an express limit before the laborers begin.
MODEL: Model the advice as requiring both a specified meal and timely communication. No valuation of Solomon’s banquet.
-/
namespace Talmud.WorkerMealReservation
open Catalog

def test (v : Person) (s : Prop) (a b : Nat) := v=«rabbi-yochanan-b-matia» ∧ (s ∧ a<b)

def attribution14 : List String := ["וכשבא", "אצל", "אביו", "אמר", "לו", "בני", "אפילו", "אם", "אתה", "עושה", "להם", "כסעודת", "שלמה", "בשעתו", "לא", "יצאת", "ידי", "חובתך", "עמהן", "שהן", "בני", "אברהם", "יצחק", "ויעקב", "אלא", "עד", "שלא", "יתחילו", "במלאכה", "צא", "ואמור", "להם", "על", "מנת", "שאין", "לכם", "עלי", "אלא", "פת", "וקטנית", "בלבד", "רבן", "שמעון", "בן", "גמליאל", "אומר", "לא", "היה", "צריך", "לומר", "הכל", "כמנהג", "המדינה:"]

def participant (p : Person) : Bool :=
  if p = «king-solomon» then decide ((attribution14.drop 12).take 1 = ["שלמה"]) else
  if p = «abraham» then decide ((attribution14.drop 21).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((attribution14.drop 22).take 1 = ["יצחק"]) else
  if p = «jacob» then decide ((attribution14.drop 23).take 1 = ["ויעקב"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution14.drop 41).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem criterion (s : Prop) (a b k : Nat) (q : test «rabbi-yochanan-b-matia» s a b) :
    (participant «king-solomon» = true ∧
     participant «abraham» = true ∧
     participant «isaac» = true ∧
     participant «jacob» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (test «rabbi-yochanan-b-matia» s (a+k) b ↔ k<b-a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (s : Prop) (a b c : Nat) (q : test «rabbi-yochanan-b-matia» s a b) (k : ¬test «rabbi-yochanan-b-matia» s a c) :
    (participant «king-solomon» = true ∧
     participant «abraham» = true ∧
     participant «isaac» = true ∧
     participant «jacob» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (c≤a ∧ c<b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.WorkerMealReservation
