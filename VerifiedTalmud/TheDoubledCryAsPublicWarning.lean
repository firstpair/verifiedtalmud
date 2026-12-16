import VerifiedTalmud.Catalog
/-! 5a:17–18. The baraita connects notification with prayer. Removing the repeated word yields the proposed sufficient form for that single purpose. The second occurrence supplies the textual basis for warning others to avoid impurity alongside the appeal for mercy. -/
namespace Talmud.TheDoubledCryAsPublicWarning
open Catalog

def paragraph17 : List String := ["והאי", "להכי", "הוא", "דאתא", "ההוא", "מיבעי", "ליה", "לכדתניא", "וטמא", "טמא", "יקרא", "צריך", "להודיע", "צערו", "לרבים", "ורבים", "מבקשין", "עליו", "רחמים"]
def paragraph18 : List String := ["א\"כ", "ליכתוב", "וטמא", "יקרא", "מאי", "וטמא", "טמא", "שמעת", "מינה", "תרתי"]

def words : List String := paragraph17 ++ paragraph18
abbrev calls134 := (paragraph17.drop 8).take 3
abbrev shorter134 := (paragraph18.drop 2).take 2

theorem textualCase  :
    ((words.drop 8).take 3 = ["וטמא", "טמא", "יקרא"] ∧
     (words.drop 11).take 8 = ["צריך", "להודיע", "צערו", "לרבים", "ורבים", "מבקשין", "עליו", "רחמים"]) ∧
    (calls134.take 1 ++ calls134.drop 2 = shorter134 ∧ shorter134 = ["וטמא","יקרא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["מאי", "וטמא", "טמא", "שמעת", "מינה", "תרתי"]) ∧
    ((calls134.drop 1).take 1 = ["טמא"] ∧ calls134.length = shorter134.length + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDoubledCryAsPublicWarning
