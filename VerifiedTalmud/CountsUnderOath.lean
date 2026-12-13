import VerifiedTalmud.Catalog
/-! 32b:8. Extract the numbers from the two opinions and the two sworn reports separately. -/
namespace Talmud.CountsUnderOath
open Catalog

def words : List String := ["בעל", "מום", "ששימש", "בטומאה", "רבי", "חייא", "אומר", "חייב", "שתים", "בר", "קפרא", "אומר", "אין", "חייב", "אלא", "אחת", "קפץ", "ר'", "חייא", "ונשבע", "העבודה", "כך", "שמעתי", "מרבי", "שתים", "קפץ", "בר", "קפרא", "ונשבע", "העבודה", "כך", "שמעתי", "מרבי", "אחת"]

def number : Option String → Option Nat
  | some "אחת" => some 1
  | some "שתים" => some 2
  | _ => none
def statement (p : Person) := number (if p = «rabbi-chiyya» then words[8]? else if p = «bar-kappara» then words[15]? else none)
def reported (p teacher : Person) :=
  if teacher = «rabi» then number (if p = «rabbi-chiyya» then words[24]? else if p = «bar-kappara» then words[33]? else none) else none
theorem internal : statement «rabbi-chiyya» = reported «rabbi-chiyya» «rabi» ∧ statement «bar-kappara» = reported «bar-kappara» «rabi» ∧
    reported «rabbi-chiyya» «rabi» = some 2 ∧ reported «bar-kappara» «rabi» = some 1 := by decide
theorem conflict (n : Nat) : ¬(reported «rabbi-chiyya» «rabi» = some n ∧ reported «bar-kappara» «rabi» = some n) := by
  rintro ⟨a,b⟩
  exact (by decide : reported «rabbi-chiyya» «rabi» ≠ reported «bar-kappara» «rabi») (a.trans b.symm)
theorem difference (m n : Nat) (h : reported «rabbi-chiyya» «rabi» = some m) (k : reported «bar-kappara» «rabi» = some n) :
    m = n+1 := by
  have u := internal.2.2
  rw [u.1] at h
  rw [u.2] at k
  simp at h k; omega

end Talmud.CountsUnderOath
