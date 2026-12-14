import VerifiedTalmud.Catalog
/-! 17a:2. The flag marks a strict judgment. The statement is counterfactual in the source. Split the three named patriarchs into any two groups. -/
namespace Talmud.PatriarchsUnderRebuke
open Catalog

def words : List String := ["תניא", "רבי", "אליעזר", "הגדול", "אומר", "אלמלא", "בא", "הקב\"ה", "עם", "אברהם", "יצחק", "ויעקב", "בדין", "אין", "יכולין", "לעמוד", "מפני", "תוכחה", "שנאמר", "(שמואל", "א", "יב,", "ז)", "ועתה", "התיצבו", "ואשפטה", "אתכם", "לפני", "ה'", "את", "כל", "צדקות", "ה'", "אשר", "עשה", "אתכם", "ואת", "אבותיכם"]

abbrev stands (strictJudgment : Bool) := !strictJudgment

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["אליעזר", "הגדול"]) else
  if p = «abraham» then decide ((words.drop 9).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((words.drop 10).take 1 = ["יצחק"]) else
  if p = «jacob» then decide ((words.drop 11).take 1 = ["ויעקב"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 13).take 5 = ["אין", "יכולין", "לעמוד", "מפני", "תוכחה"]) ∧
    (stands j = false ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (n s j : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 9).take 3 = ["אברהם", "יצחק", "ויעקב"]) ∧
    (n = 3 → s ≤ n → j = n - s → s + j = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PatriarchsUnderRebuke
