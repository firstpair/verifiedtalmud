import VerifiedTalmud.Catalog
/-! 13b:2. Use one for seclusion and two for a ruin. Separate lists denote separate cases. Use the proposed single case of seclusion in a ruin. Do not select among the numbered Rav Asi entries. -/
namespace Talmud.ZeirisTwoCasesAndTheSingleSecludedRuin
open Catalog

def words : List String := ["בשלמא", "לזעירי", "היינו", "דקתני", "תרתי", "לסתר", "או", "לחורבה", "אלא", "לרב", "אסי", "דאמר", "נבעלה", "תרתי", "למה", "לי", "חדא", "קתני", "לסתר", "דחורבה"]

abbrev reading (combined : Bool) := if combined then [[1,2]] else [[1],[2]]
abbrev firstReader := «zeiri»

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 1).take 1 = ["לזעירי"]) else
  false

theorem textualCase  :
    (inPassage «zeiri» = true ∧
     (words.drop 0).take 8 = ["בשלמא", "לזעירי", "היינו", "דקתני", "תרתי", "לסתר", "או", "לחורבה"]) ∧
    (firstReader = «zeiri» ∧ (reading false).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «zeiri» = true ∧
     (words.drop 8).take 12 = ["אלא", "לרב", "אסי", "דאמר", "נבעלה", "תרתי", "למה", "לי", "חדא", "קתני", "לסתר", "דחורבה"]) ∧
    ((reading b).flatten = [1,2] ∧ ((reading b).length = 1 ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ZeirisTwoCasesAndTheSingleSecludedRuin
