import VerifiedTalmud.Catalog
/-! 2a:6–7. The first flag marks an heir and the second Rabbi Meir’s view. Rabbi Yehuda denies an heir both laying of hands and substitution. He learns the start of consecration from its end, so the heir’s power to substitute follows his power to lay hands. -/
namespace Talmud.HeirSubstitutes
open Catalog

def paragraph6 : List String := ["דתנן", "יורש", "סומך", "יורש", "ממיר", "דברי", "ר'", "מאיר", "ר'", "יהודה", "אומר", "יורש", "אינו", "סומך", "ויורש", "אינו", "ממיר"]
def paragraph7 : List String := ["מאי", "טעמא", "דרבי", "יהודה", "יליף", "תחילת", "הקדש", "מסוף", "הקדש", "מה", "סוף", "הקדש", "יורש", "אינו", "סומך", "אף", "תחילת", "הקדש", "יורש", "אינו", "ממיר"]

def words : List String := paragraph6 ++ paragraph7
abbrev substitutes (heir meirView : Bool) := !heir || meirView
abbrev heirSubstitutes (heirLeans : Bool) := heirLeans

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 3 = ["יהודה", "אומר", "יורש"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 6 = ["יורש", "אינו", "סומך", "ויורש", "אינו", "ממיר"]) ∧
    (substitutes true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 12 = ["מה", "סוף", "הקדש", "יורש", "אינו", "סומך", "אף", "תחילת", "הקדש", "יורש", "אינו", "ממיר"]) ∧
    (heirSubstitutes false = false ∧ (heirSubstitutes l = true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.HeirSubstitutes
