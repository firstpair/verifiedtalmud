import VerifiedTalmud.Catalog
/-! 15a:10–12. The flags mark conveying by walking and Rabbi Shimon’s view (ר״ש of the mishna, Rabbi Shimon bar Yoḥai). Intent while walking disqualifies on all views; while conveying by hand only on the Rabbis’. The flags mark that the blood has left the bird and that it has reached the altar. Intent counts between the two. -/
namespace Talmud.IntentWhileTheBloodFlies
open Catalog

def paragraph10 : List String := ["אתמר", "הולכה", "שלא", "ברגל", "מחלוקת", "ר\"ש", "ורבנן", "בהולכה", "רבתי", "דכולי", "עלמא", "לא", "פליגי", "דפסולה", "כי", "פליגי", "בהולכה", "זוטרתי"]
def paragraph11 : List String := ["מחכו", "עלה", "במערבא", "אלא", "חטאת", "העוף", "דפסולה", "בה", "מחשבה", "לר\"ש", "היכי", "משכחת", "לה", "אי", "דחשיב", "עלה", "מקמי", "דליפוק", "דם", "לא", "כלום", "היא", "ואי", "בתר", "דנפק", "דם", "איתעבידא", "ליה", "מצותו"]
def paragraph12 : List String := ["מאי", "קושיא", "דלמא", "מדפריש", "ועד", "דמטא", "למזבח"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev intentDisqualifies (greaterConveying shimonView : Bool) : Bool := greaterConveying || !shimonView
abbrev intentCounts (bloodLeft reachedAltar : Bool) : Bool := bloodLeft && !reachedAltar

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 27).take 3 = ["לר\"ש", "היכי", "משכחת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 4 = ["כי", "פליגי", "בהולכה", "זוטרתי"]) ∧
    (intentDisqualifies true s = true ∧ intentDisqualifies false true = false ∧ intentDisqualifies false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 50).take 4 = ["מדפריש", "ועד", "דמטא", "למזבח"]) ∧
    (intentCounts true false = true ∧ intentCounts false r = false ∧ intentCounts b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

end Talmud.IntentWhileTheBloodFlies
