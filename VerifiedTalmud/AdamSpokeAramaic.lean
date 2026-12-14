import VerifiedTalmud.Catalog
/-! 38b:9. Language 1 is Aramaic. Rav Yehuda citing Rav: Adam spoke Aramaic. The verse spoken in Adam’s voice uses “yakru”, read as Aramaic for “weighty”; the teaching is Rav’s, transmitted by Rav Yehuda. -/
namespace Talmud.AdamSpokeAramaic
open Catalog

def words : List String := ["ואמר", "רב", "יהודה", "אמר", "רב", "אדם", "הראשון", "בלשון", "ארמי", "ספר", "שנאמר", "(תהלים", "קלט,", "יז)", "ולי", "מה", "יקרו", "רעיך", "אל"]

abbrev languageOf (p : Person) : Nat := if p = «adam» then 1 else 0
abbrev citing (p : Person) : Person := if p = «rav-yehudah-b-yechezkel» then «rav» else p

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["ואמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "אדם"]) else
  if p = «adam» then decide ((words.drop 5).take 4 = ["אדם", "הראשון", "בלשון", "ארמי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «adam» = true ∧
     (words.drop 5).take 5 = ["אדם", "הראשון", "בלשון", "ארמי", "ספר"]) ∧
    (languageOf «adam» = 1 ∧ citing «rav-yehudah-b-yechezkel» = «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «adam» = true ∧
     (words.drop 14).take 5 = ["ולי", "מה", "יקרו", "רעיך", "אל"]) ∧
    (citing «rav-yehudah-b-yechezkel» = «rav» ∧ languageOf «rav» = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdamSpokeAramaic
