import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DoubtNotices
open Catalog
set_option autoImplicit false

/- n is the number of successive episodes with a separate notice
   of uncertainty after each. Assume a single otherwise continuous series. -/
def count (p : Person) (n : Nat) :=
  if p = «rabi» then n else if p = «rabbi-yose-b-yehudah» then min n 1 else 0

def attribution3 : List String := ["רבי", "יוסי", "ברבי", "יהודה", "ור'", "אלעזר", "ורבי", "שמעון", "אומרים", "אין", "מביא", "אלא", "אשם", "תלוי", "אחד", "שנאמר", "(ויקרא", "ה,", "יח)", "על", "שגגתו", "אשר", "שגג", "אפילו", "על", "שגגות", "הרבה", "אינו", "חייב", "אלא", "אחת"]
def attribution20 : List String := ["וכן", "אמר", "ריש", "לקיש", "כאן", "שנה", "רבי", "ידיעות", "ספק", "מחלקות", "לחטאות", "רבי", "יוחנן", "אמר", "אין", "ידיעות", "ספק", "מחלקות", "לחטאות"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-keritot-18b» then decide ((attribution3.drop 4).take 2 = ["ור'", "אלעזר"]) else
  if p = «shimon-bar-yochai» then decide ((attribution3.drop 6).take 2 = ["ורבי", "שמעון"]) else
  if p = «rabi» then decide ((attribution20.drop 5).take 2 = ["שנה", "רבי"]) else
  false

theorem gap (n : Nat) :
    (participant «rabbi-elazar-keritot-18b» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (count «rabi» n - count «rabbi-yose-b-yehudah» n = n-1 ∧
    (count «rabi» n = count «rabbi-yose-b-yehudah» n ↔ n ≤ 1)) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-yose-b-yehudah» ≠ «rabi» := by decide
  simp [count,h]
  omega

theorem concatenation (m n : Nat) (a : 0 < m) (b : 0 < n) :
    (participant «rabbi-elazar-keritot-18b» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (count «rabi» (m+n) = count «rabi» m + count «rabi» n ∧
    count «rabbi-yose-b-yehudah» m + count «rabbi-yose-b-yehudah» n =
      count «rabbi-yose-b-yehudah» (m+n) + 1) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-yose-b-yehudah» ≠ «rabi» := by decide
  simp [count,h]
  omega

def reading (p : Person) (provisional separateSin : Prop) :=
  provisional ∧ (separateSin ↔ p = «rabbi-shimon-b-lakish»)

theorem distinct_analogy :
    (participant «rabi» = true) ∧
    (∃ a b c, reading «rabbi-shimon-b-lakish» a b ∧ reading «rabbi-yochanan-b-napacha» a c ∧
      ¬(b ↔ c)) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  exact ⟨True,True,False,by simp [reading,h]⟩

end Talmud.DoubtNotices
