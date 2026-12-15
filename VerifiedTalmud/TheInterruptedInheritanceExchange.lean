import VerifiedTalmud.Catalog
/-! 115b:6. Keep the vocative as a form of address. The word Rabbi here does not independently name Rabbi Yehuda HaNasi. Count what follows the second speech marker. The legal reasoning that follows lies outside this excerpt. -/
namespace Talmud.TheInterruptedInheritanceExchange
open Catalog

def words : List String := ["אמר", "ליה", "רבי", "בכך", "אתה", "פוטרני", "אמר", "לו", "שוטה"]

abbrev challenge := (words.drop 2).take 4
abbrev rejoinder := words.drop 8

theorem textualCase  :
    ((words.drop 0).take 6 = ["אמר", "ליה", "רבי", "בכך", "אתה", "פוטרני"]) ∧
    (challenge.head? = some "רבי" ∧ challenge.getLast? = some "פוטרני") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["אמר", "לו", "שוטה"]) ∧
    (rejoinder = ["שוטה"] ∧ rejoinder.length < challenge.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheInterruptedInheritanceExchange
