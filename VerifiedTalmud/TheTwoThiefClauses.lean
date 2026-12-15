import VerifiedTalmud.Catalog
/-! 63b:5–6. Compare the conditional particle and predicate on either side of the inserted negation. Compare the baraita’s two closing glosses at this stage of its argument. -/
namespace Talmud.TheTwoThiefClauses
open Catalog

def paragraph5 : List String := ["מנהני", "מילי", "דתנו", "רבנן", "(שמות", "כב,", "ו)", "אם", "ימצא", "הגנב", "בטוען", "טענת", "גנב", "הכתוב", "מדבר"]
def paragraph6 : List String := ["אתה", "אומר", "בטוען", "טענת", "גנב", "או", "אינו", "אלא", "בגנב", "עצמו", "כשהוא", "אומר", "אם", "לא", "ימצא", "הגנב", "בטוען", "טענת", "גנב", "הכתוב", "מדבר"]

def words : List String := paragraph5 ++ paragraph6
abbrev positiveClause := (paragraph5.drop 7).take 3
abbrev negativeClause := (paragraph6.drop 12).take 4

theorem textualCase  :
    ((words.drop 7).take 3 = ["אם", "ימצא", "הגנב"] ∧
     (words.drop 27).take 4 = ["אם", "לא", "ימצא", "הגנב"]) ∧
    (positiveClause = ["אם","ימצא","הגנב"] ∧ negativeClause = ["אם","לא","ימצא","הגנב"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["בטוען", "טענת", "גנב", "הכתוב", "מדבר"] ∧
     (words.drop 20).take 5 = ["או", "אינו", "אלא", "בגנב", "עצמו"] ∧
     (words.drop 31).take 5 = ["בטוען", "טענת", "גנב", "הכתוב", "מדבר"]) ∧
    (paragraph5.drop 10 = paragraph6.drop 16 ∧ paragraph5.drop 10 = ["בטוען","טענת","גנב","הכתוב","מדבר"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoThiefClauses
