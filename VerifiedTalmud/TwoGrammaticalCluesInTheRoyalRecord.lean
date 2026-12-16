import VerifiedTalmud.Catalog
/-! 15b:22. The gloss repeats the passive verb with a prefix and adds that the records were read by themselves. The written form precedes the proposed noun for a writing. The explanation of the renewed inscription continues on 16a. -/
namespace Talmud.TwoGrammaticalCluesInTheRoyalRecord
open Catalog

def words : List String := ["ויהיו", "נקראים", "מלמד", "שנקראים", "מאיליהן", "וימצא", "כתוב", "כתב", "מבעי", "ליה", "מלמד"]

abbrev reading177 := words.take 5
abbrev contrast177 := (words.drop 5).take 5

theorem textualCase  :
    ((words.drop 0).take 5 = ["ויהיו", "נקראים", "מלמד", "שנקראים", "מאיליהן"]) ∧
    (reading177[1]? = some "נקראים" ∧ reading177.drop 3 = ["ש" ++ "נקראים","מאיליהן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["וימצא", "כתוב", "כתב", "מבעי", "ליה"]) ∧
    (contrast177 = ["וימצא","כתוב","כתב","מבעי","ליה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoGrammaticalCluesInTheRoyalRecord
