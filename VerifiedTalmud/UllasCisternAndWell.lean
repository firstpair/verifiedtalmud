import VerifiedTalmud.Catalog
/-! 19a:13. The first clause speaks of drinking from a cistern. The second describes flow from a well. Initially the learner gathers existing knowledge. Ultimately the learner produces new insights. The answer abbreviates the first clause and repeats the second in full. -/
namespace Talmud.UllasCisternAndWell
open Catalog

def words : List String := ["עולא", "רמי", "כתיב", "(משלי", "ה,", "טו)", "שתה", "מים", "מבורך", "וכתיב", "ונוזלים", "מתוך", "בארך", "בתחלה", "שתה", "מבורך", "ולבסוף", "ונוזלים", "מתוך", "בארך"]

abbrev cistern461 := (words.drop 6).take 3
abbrev well461 := (words.drop 10).take 3

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 1 = ["עולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 6).take 7 = ["שתה", "מים", "מבורך", "וכתיב", "ונוזלים", "מתוך", "בארך"]) ∧
    (cistern461 = ["שתה","מים","מבורך"] ∧ well461 = ["ונוזלים","מתוך","בארך"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 13).take 7 = ["בתחלה", "שתה", "מבורך", "ולבסוף", "ונוזלים", "מתוך", "בארך"]) ∧
    (words.drop 13 = ["בתחלה","שתה","מבורך","ולבסוף"] ++ well461) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UllasCisternAndWell
