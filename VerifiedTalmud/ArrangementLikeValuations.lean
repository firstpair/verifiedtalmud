import VerifiedTalmud.Catalog
/-! 113b:6. Valuations. Creditors like valuations. -/
namespace Talmud.ArrangementLikeValuations
open Catalog

def words : List String := ["כדרך", "שמסדרין", "לבע\"ח", "כך", "מסדרין", "בערכין", "כלפי", "לייא", "עיקר", "סידור", "בערכין", "כתיב", "אלא", "אימא", "כדרך", "שמסדרין", "בערכין", "כך", "מסדרין", "בבע\"ח"]

abbrev valuationsSource4928 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 4 = ["עיקר", "סידור", "בערכין", "כתיב"]) ∧
    (valuationsSource4928 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 8 = ["אלא", "אימא", "כדרך", "שמסדרין", "בערכין", "כך", "מסדרין", "בבע\"ח"]) ∧
    (valuationsSource4928 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArrangementLikeValuations
