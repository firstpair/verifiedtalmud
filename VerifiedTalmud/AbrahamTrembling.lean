import VerifiedTalmud.Catalog
/-! 32a:8. Record the stated attribution. The flags record hearing the command to be wholehearted and then the promise of the covenant. -/
namespace Talmud.AbrahamTrembling
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "בשעה", "שאמר", "לו", "הקב\"ה", "לאברהם", "אבינו", "התהלך", "לפני", "והיה", "תמים", "(בראשית", "יז,", "א)", "אחזתו", "רעדה", "אמר", "שמא", "יש", "בי", "דבר", "מגונה", "כיוון", "שאמר", "לו", "ואתנה", "בריתי", "ביני", "ובינך", "(בראשית", "יז,", "ב)", "נתקררה", "דעתו"]

abbrev inNameOf (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» then some «rav» else none
abbrev trembling (heardFirst heardSecond : Bool) := heardFirst && !heardSecond

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "בשעה"]) else
  if p = «abraham» then decide ((words.drop 9).take 1 = ["לאברהם"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) ∧
    (inNameOf «rav-yehudah-b-yechezkel» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 18).take 8 = ["אחזתו", "רעדה", "אמר", "שמא", "יש", "בי", "דבר", "מגונה"] ∧
     (words.drop 36).take 2 = ["נתקררה", "דעתו"]) ∧
    (trembling true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AbrahamTrembling
