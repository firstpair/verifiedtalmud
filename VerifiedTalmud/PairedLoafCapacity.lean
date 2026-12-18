import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 92b:12. Rabbi Meir, Rabbi Yehuda and Rabbi Shimon disagree about carrying the mass jointly.
MODEL: Take two carriers of the same positive individual capacity c and a load n carried together. Model feasibility by additive capacity and compare predictions p for liability, excluding asymmetric assistance.
-/
namespace Talmud.PairedLoafCapacity
open Catalog

def test (v : Person) (p : Prop) (c n : Nat) := 0<c ∧ 0<n ∧ n≤2*c ∧ (v=«rabbi-meir» ∧ p ∨ v=«rabbi-yehudah-b-ilai» ∧ (p ↔ c<n) ∨ v=«shimon-bar-yochai» ∧ ¬p)

def attribution12 : List String := ["תניא", "נמי", "הכי", "המוציא", "ככר", "לרשות", "הרבים", "חייב", "הוציאו", "שנים", "רבי", "מאיר", "מחייב", "ורבי", "יהודה", "אומר", "אם", "לא", "יכול", "אחד", "להוציאו", "והוציאו", "שנים", "חייבין", "ואם", "לאו", "פטורים", "ורבי", "שמעון", "פוטר", "מנא", "הני", "מילי", "דתנו", "רבנן", "(ויקרא", "ד,", "כז)", "בעשותה", "העושה", "את", "כולה", "ולא", "העושה", "את", "מקצתה", "כיצד", "שנים", "שהיו", "אוחזין", "במלגז", "ולוגזין", "בכרכר", "ושובטין", "בקולמוס", "וכותבין", "בקנה", "והוציאו", "לרשות", "הרבים", "יכול", "יהו", "חייבין", "תלמוד", "לומר", "בעשותה", "העושה", "את", "כולה", "ולא", "העושה", "מקצתה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution12.drop 8).take 4 = ["הוציאו", "שנים", "רבי", "מאיר"]) else
  if p = «shimon-bar-yochai» then decide ((attribution12.drop 27).take 4 = ["ורבי", "שמעון", "פוטר", "מנא"]) else
  false

theorem criterion (c n : Nat) (q : test «rabbi-meir» True c n) :
    (participant «shimon-bar-yochai» = true) ∧
    ((test «rabbi-yehudah-b-ilai» True c n ↔ c<n) ∧ (test «rabbi-yehudah-b-ilai» False c n ↔ n≤c)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (c n k : Nat) (q : test «rabbi-yehudah-b-ilai» False c n) :
    (participant «rabbi-meir» = true) ∧
    (test «rabbi-yehudah-b-ilai» True c (n+k) ∧ test «shimon-bar-yochai» False c (n+k) ↔ c-n<k ∧ k≤2*c-n) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.PairedLoafCapacity
