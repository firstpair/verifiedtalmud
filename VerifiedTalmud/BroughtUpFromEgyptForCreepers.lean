import VerifiedTalmud.Catalog
/-! 61b:9–11. As the school of Rabbi Yishmael taught, the exodus would have been worthwhile for this alone. The first flag says the food is repulsive, the second that the reward is greater than for other commandments. No; but these creatures are repulsive to eat, so abstaining from them earns the special phrase. Rav Ḥanina and Ravina speak only as “he said to him” and are not linked. -/
namespace Talmud.BroughtUpFromEgyptForCreepers
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "אנא", "המעלה", "קא", "קשיא", "לי", "מאי", "שנא", "הכא", "המעלה", "דכתב", "רחמנא"]
def paragraph10 : List String := ["א\"ל", "לכדתנא", "דבי", "רבי", "ישמעאל", "דתנא", "דבי", "רבי", "ישמעאל", "אמר", "הקב\"ה", "אילמלא", "(לא)", "העליתי", "את", "ישראל", "ממצרים", "אלא", "בשביל", "דבר", "זה", "שאין", "מטמאין", "בשרצים", "דיי"]
def paragraph11 : List String := ["א\"ל", "ומי", "נפיש", "אגרייהו", "טפי", "מרבית", "ומציצית", "וממשקלות", "א\"ל", "אע\"ג", "דלא", "נפיש", "אגרייהו", "טפי", "מאיסי", "למכלינהו:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev specialPhrase (repulsive rewardGreater : Bool) : Bool := repulsive || rewardGreater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 18).take 5 = ["דתנא", "דבי", "רבי", "ישמעאל", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 30).take 8 = ["אלא", "בשביל", "דבר", "זה", "שאין", "מטמאין", "בשרצים", "דיי"]) ∧
    (specialPhrase true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 48).take 6 = ["דלא", "נפיש", "אגרייהו", "טפי", "מאיסי", "למכלינהו:"]) ∧
    (specialPhrase true r = true ∧ specialPhrase false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BroughtUpFromEgyptForCreepers
