import VerifiedTalmud.Catalog
/-! 25b:12. The first flag marks a cistern below the tree, whose roots extend down and breach its walls, the second that the roots break up the cistern floor from below; either requires distance. With the cistern above (first flag false), the roots still hollow the ground and spoil the cistern floor (second flag), so the tree must be distanced. The speaker, Rabbi Ḥagga in the name of Rabbi Yosei, is left unnamed: the catalog’s Rabbi Haggai is spelled חגי and the Amora Rabbi Yosei is not identified here. -/
namespace Talmud.TreeAboveTheCistern
open Catalog

def words : List String := ["גמ׳", "תנא", "בין", "שהבור", "למטה", "ואילן", "למעלה", "בין", "שהבור", "למעלה", "ואילן", "למטה", "בשלמא", "בור", "למטה", "ואילן", "למעלה", "קא", "אזלין", "שרשין", "מזקי", "לה", "לבור", "אלא", "בור", "למעלה", "ואילן", "למטה", "אמאי", "אמר", "רבי", "חגא", "בשם", "רבי", "יוסי", "מפני", "שמחלידין", "את", "הקרקע", "ומלקין", "קרקעיתה", "של", "בור:"]

abbrev mustDistance (cisternBelow rootsBreachFloor : Bool) := cisternBelow || rootsBreachFloor

theorem textualCase (r : Bool) :
    ((words.drop 12).take 8 = ["בשלמא", "בור", "למטה", "ואילן", "למעלה", "קא", "אזלין", "שרשין"]) ∧
    (mustDistance true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 35).take 4 = ["מפני", "שמחלידין", "את", "הקרקע"]) ∧
    (mustDistance false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TreeAboveTheCistern
