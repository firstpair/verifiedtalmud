import VerifiedTalmud.Catalog
/-! 13b:11. The permissive view accepts and the restrictive view rejects in both populations. Record whether that fixed result agrees with the local majority. Reversing the majority always reverses agreement. Moving to the opposite majority preserves agreement with it exactly when the rule also changes. Neither majority by itself resolves the dispute. -/
namespace Talmud.YehoshuaAndTwoOpposingMajorities
open Catalog

def words : List String := ["ותיפוק", "ליה", "דהתם", "רוב", "פסולין", "אצלה", "והכא", "רוב", "כשרין", "אצלה", "מסייע", "ליה", "לרבי", "יהושע", "בן", "לוי", "דאמר", "רבי", "יהושע", "בן", "לוי", "לדברי", "המכשיר", "מכשיר", "אפילו", "ברוב", "פסולין", "לדברי", "הפוסל", "פוסל", "אפילו", "ברוב", "כשרים"]

def follows (strict majority : Bool) := strict == !majority

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 13).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (s m : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 23).take 4 = ["מכשיר", "אפילו", "ברוב", "פסולין"] ∧
     (words.drop 29).take 4 = ["פוסל", "אפילו", "ברוב", "כשרים"]) ∧
    (follows s m ≠ follows s (!m)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (a b m : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 3).take 3 = ["רוב", "פסולין", "אצלה"] ∧
     (words.drop 7).take 3 = ["רוב", "כשרין", "אצלה"] ∧
     (words.drop 21).take 3 = ["לדברי", "המכשיר", "מכשיר"]) ∧
    (follows a m = follows b (!m) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases m <;> decide

end Talmud.YehoshuaAndTwoOpposingMajorities
