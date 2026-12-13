import VerifiedTalmud.Catalog
/-! 5a:17. Number the opening day one. When at least two days are included, precisely the last included day remains eligible while the next day does not. Starting on a valid makeup day, the largest permitted delay is the remaining distance to the inclusive endpoint. -/
namespace Talmud.RavaAndTheFinalFestivalDay
open Catalog

def words : List String := ["רבא", "אמר", "חגיגה", "כל", "זמן", "חגיגה", "מאחרין", "טפי", "לא", "דתנן", "מי", "שלא", "חג", "ביו\"ט", "הראשון", "של", "חג", "חוגג", "והולך", "את", "כל", "הרגל", "כולו", "ויום", "טוב", "האחרון", "של", "חג", "עבר", "הרגל", "ולא", "חג", "אינו", "חייב", "באחריותו"]

def makeup (day last : Nat) := 1 < day ∧ day ≤ last

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (n d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 5 = ["מי", "שלא", "חג", "ביו\"ט", "הראשון"] ∧
     (words.drop 23).take 5 = ["ויום", "טוב", "האחרון", "של", "חג"] ∧
     (words.drop 28).take 2 = ["עבר", "הרגל"]) ∧
    (1 < n → (makeup d n ∧ ¬ makeup (d+1) n ↔ d = n)) := by
  refine ⟨by decide, ?_⟩
  unfold makeup
  omega

theorem consequence (d n k : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 6 = ["כל", "זמן", "חגיגה", "מאחרין", "טפי", "לא"] ∧
     (words.drop 17).take 6 = ["חוגג", "והולך", "את", "כל", "הרגל", "כולו"]) ∧
    (makeup d n → (makeup (d+k) n ↔ k ≤ n-d)) := by
  refine ⟨by decide, ?_⟩
  unfold makeup
  omega

end Talmud.RavaAndTheFinalFestivalDay
