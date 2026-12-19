import VerifiedTalmud.Catalog
/-! 8b:12. Use days numbered from zero within a Jubilee of positive length. Both intervals include the beginning described by Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka, but only the extended interval includes the first day of the following year. With the boundary at n, take any proposed time in the fifty-first year. None belongs to the fiftieth year under the closing rule. This says nothing about extending other holy periods. -/
namespace Talmud.JubileeAndTheNextYear
open Catalog

def words : List String := ["תניא", "אידך", "יובל", "היא", "מה", "תלמוד", "לומר", "לפי", "שנאמר", "וקדשתם", "את", "שנת", "החמשים", "יכול", "כשם", "שמתקדשת", "והולכת", "מתחילתה", "כך", "מתקדשת", "והולכת", "בסופה", "ואל", "תתמה", "שהרי", "מוסיפין", "מחול", "על", "קדש", "תלמוד", "לומר", "(ויקרא", "כה,", "יא)", "יובל", "היא", "שנת", "החמשים", "שנת", "החמשים", "אתה", "מקדש", "ואי", "אתה", "מקדש", "שנת", "החמשים", "ואחת"]

def context8bp9 : List String := ["הא", "מני", "רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקא", "היא", "דתניא", "(ויקרא", "כה,", "י)", "וקדשתם", "את", "שנת", "החמשים", "שנה", "מה", "ת\"ל", "לפי", "שנאמר", "ביוה\"כ", "יכול", "לא", "תהא", "מתקדשת", "אלא", "מיוה\"כ", "ואילך", "ת\"ל", "וקדשתם", "את", "שנת", "החמשים", "מלמד", "שמתקדשת", "והולכת", "מתחילתה"]
def fullYear (length day : Nat) := day < length
def extended (length day : Nat) := day ≤ length
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((context8bp9.drop 2).take 8 = ["רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 14).take 8 = ["כשם", "שמתקדשת", "והולכת", "מתחילתה", "כך", "מתקדשת", "והולכת", "בסופה"]) ∧
    (((context8bp9.drop 37).take 4 = ["מלמד", "שמתקדשת", "והולכת", "מתחילתה"]) ∧ (0 < n → fullYear n 0 ∧ extended n 0 ∧ ¬ fullYear n n ∧ extended n n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold fullYear extended; omega

theorem consequence (n t : Nat) :
    ((words.drop 38).take 10 = ["שנת", "החמשים", "אתה", "מקדש", "ואי", "אתה", "מקדש", "שנת", "החמשים", "ואחת"]) ∧
    (n ≤ t → ¬ fullYear n t) := by
  refine ⟨by decide, ?_⟩
  unfold fullYear; omega

end Talmud.JubileeAndTheNextYear
