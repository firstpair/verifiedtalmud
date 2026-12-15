import VerifiedTalmud.Catalog
/-! 57b:2. The flags mark an onion uprooted in the Sabbatical Year and replanted in the eighth. Its growth is permitted and its root forbidden, and the growth exceeded the root. He has no catalog entry. The first flag marks that the question was asked, the second a known answer. He had no answer to give. -/
namespace Talmud.OnionReplantedInTheEighthYear
open Catalog

def words : List String := ["גמ׳", "האומר", "לאשתו", "קונם", "מעשה", "ידיך", "עלי", "קונם", "הן", "על", "פי", "קונם", "הן", "לפי", "וכו':", "ישמעאל", "איש", "כפר", "ימא", "ואמרי", "לה", "איש", "כפר", "דימא", "העלה", "בידו", "בצל", "שעקרו", "בשביעית", "ונטעו", "בשמינית", "ורבו", "גידוליו", "על", "עיקרו", "והכי", "קא", "מיבעיא", "ליה", "גידוליו", "היתר", "ועיקרו", "אסור", "כיון", "דרבו", "גידוליו", "מעיקרו", "אותן", "גידולי", "היתר", "מעלין", "את", "האיסור", "או", "לא", "אתא", "לקמיה", "דרבי", "אמי", "לא", "הוה", "בידיה"]

abbrev atIssue (uprootedSeventh plantedEighth : Bool) : Bool := uprootedSeventh && plantedEighth
abbrev resolved (asked answerKnown : Bool) : Bool := asked && answerKnown

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 58).take 1 = ["אמי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 26).take 5 = ["בצל", "שעקרו", "בשביעית", "ונטעו", "בשמינית"]) ∧
    (atIssue true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 59).take 3 = ["לא", "הוה", "בידיה"]) ∧
    (resolved true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnionReplantedInTheEighthYear
