import VerifiedTalmud.Catalog
/-! 6b:29. TEXTUAL COUNT Rav Huna’s five voices in the cited words of Jeremiah. Preserve both forms of the word with and without the conjunction. -/
namespace Talmud.WeddingVoices
open Catalog

def verse : List String := ["קול", "ששון", "וקול", "שמחה", "קול", "חתן", "וקול", "כלה", "קול", "אומרים", "הודו", "את", "ה'", "צבאות"]

def countVoices (p : Person) (ws : List String) :=
  if p = «rav-huna» then ws.count "קול" + ws.count "וקול" else 0

theorem split : countVoices «rav-huna» verse = 5 ∧ verse.count "קול" = 3 ∧ verse.count "וקול" = 2 := by decide

theorem repeated (xs : List String) :
    countVoices «rav-huna» (verse ++ xs) = 5 + countVoices «rav-huna» xs := by
  simp only [countVoices,ite_true,List.count_append]
  have a : verse.count "קול" = 3 := by decide
  have b : verse.count "וקול" = 2 := by decide
  omega

end Talmud.WeddingVoices
