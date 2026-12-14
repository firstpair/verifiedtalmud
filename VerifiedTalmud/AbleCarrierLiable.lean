import VerifiedTalmud.Catalog
/-! 93a:5. The flag records that the person could have carried the object alone. Mere assistance has no legal substance. The objector, Rav Hamnuna, has namesakes and is not entered. -/
namespace Talmud.AbleCarrierLiable
open Catalog

def words : List String := ["אמר", "מר", "זה", "יכול", "וזה", "אינו", "יכול", "דברי", "הכל", "חייב", "הי", "מנייהו", "מיחייב", "אמר", "רב", "חסדא", "זה", "שיכול", "דאי", "זה", "שאינו", "יכול", "מאי", "קא", "עביד", "אמר", "ליה", "רב", "המנונא", "דקא", "מסייע", "בהדיה", "אמר", "ליה", "מסייע", "אין", "בו", "ממש"]

abbrev liable (able : Bool) := able

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 15).take 1 = ["חסדא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 13).take 5 = ["אמר", "רב", "חסדא", "זה", "שיכול"]) ∧
    (liable a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 34).take 4 = ["מסייע", "אין", "בו", "ממש"]) ∧
    (liable a ≠ liable b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AbleCarrierLiable
