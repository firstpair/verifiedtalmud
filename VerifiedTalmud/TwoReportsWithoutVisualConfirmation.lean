import VerifiedTalmud.Catalog
/-! 122a:5–6. Both narratives end by permitting the wife to remarry. Compare the common verb and object marker before the final word with differing punctuation. The first reports finding nobody there. The second reports failure of recognition. The two verbs occur in separate accounts. -/
namespace Talmud.TwoReportsWithoutVisualConfirmation
open Catalog

def paragraph5 : List String := ["מתני׳", "מעידין", "לאור", "הנר", "ולאור", "הלבנה", "ומשיאין", "על", "פי", "בת", "קול", "מעשה", "באחד", "שעמד", "על", "ראש", "ההר", "ואמר", "איש", "פלוני", "בן", "פלוני", "ממקום", "פלוני", "מת", "הלכו", "ולא", "מצאו", "שם", "אדם", "והשיאו", "את", "אשתו"]
def paragraph6 : List String := ["ושוב", "מעשה", "בצלמון", "באחד", "שאמר", "אני", "איש", "פלוני", "בן", "איש", "פלוני", "נשכני", "נחש", "והרי", "אני", "מת", "והלכו", "ולא", "הכירוהו", "והלכו", "והשיאו", "את", "אשתו:"]

def words : List String := paragraph5 ++ paragraph6
abbrev ending159 (xs : List String) := (xs.drop (xs.length - 3)).take 2

theorem textualCase  :
    ((words.drop 25).take 8 = ["הלכו", "ולא", "מצאו", "שם", "אדם", "והשיאו", "את", "אשתו"] ∧
     (words.drop 49).take 7 = ["והלכו", "ולא", "הכירוהו", "והלכו", "והשיאו", "את", "אשתו:"]) ∧
    (ending159 paragraph5 = ["והשיאו","את"] ∧ ending159 paragraph6 = ending159 paragraph5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 4 = ["ולא", "מצאו", "שם", "אדם"] ∧
     (words.drop 50).take 2 = ["ולא", "הכירוהו"]) ∧
    ("מצאו" ∈ paragraph5 ∧ "מצאו" ∉ paragraph6 ∧ "הכירוהו" ∈ paragraph6 ∧ "הכירוהו" ∉ paragraph5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReportsWithoutVisualConfirmation
