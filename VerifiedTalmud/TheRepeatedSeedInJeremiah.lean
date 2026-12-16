import VerifiedTalmud.Catalog
/-! 5b:6. Both nouns occur in the same verse. Flattening the two parses produces the same list of nouns. Repeating seed divides the nouns into separate phrases and defeats the proposed parallel to a single joint expression. -/
namespace Talmud.TheRepeatedSeedInJeremiah
open Catalog

def words : List String := ["וכל", "היכא", "דכתיב", "אדם", "ובהמה", "מעליותא", "היא", "והא", "כתיב", "(ירמיהו", "לא,", "כז)", "וזרעתי", "את", "בית", "ישראל", "זרע", "אדם", "וזרע", "בהמה", "התם", "הא", "חלקיה", "קרא", "זרע", "אדם", "לחוד", "וזרע", "בהמה", "לחוד"]

abbrev groups342 (repeated : Bool) := if repeated then [["human"],["animal"]] else [["human","animal"]]

theorem textualCase  :
    ((words.drop 0).take 7 = ["וכל", "היכא", "דכתיב", "אדם", "ובהמה", "מעליותא", "היא"] ∧
     (words.drop 16).take 4 = ["זרע", "אדם", "וזרע", "בהמה"]) ∧
    ((groups342 true).flatten = (groups342 false).flatten) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 10 = ["התם", "הא", "חלקיה", "קרא", "זרע", "אדם", "לחוד", "וזרע", "בהמה", "לחוד"]) ∧
    ((groups342 true).length = 2 ∧ (groups342 false).length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRepeatedSeedInJeremiah
