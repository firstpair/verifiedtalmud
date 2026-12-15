import VerifiedTalmud.Catalog
/-! 67a:1–2. Assume a distinct scribe and two designated witnesses. Either one of those witnesses may be retained. The response pairs retrospective validity with prospective discouragement to explain rarity. Compare the ordered words of the ruling. -/
namespace Talmud.TheScribeAndTheTwoNamedWitnesses
open Catalog

def paragraph1 : List String := ["אמרו", "לסופר", "ויכתוב", "ולפלוני", "ופלוני", "ויחתמו", "ומשום", "כיסופא", "דסופר", "חיישי", "ומחתמי", "חד", "מהנך", "סהדי", "וסופר", "בהדייהו", "ובעל", "לא", "אמר", "הכי"]
def paragraph2 : List String := ["כיון", "דאמר", "מר", "כשר", "ולא", "תעשה", "כן", "בישראל", "לא", "שכיח"]

def words : List String := paragraph1 ++ paragraph2
abbrev instructed57 (first second scribe : Bool) := first && second && !scribe
abbrev count57 (a b c : Bool) := (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)

theorem textualCase (a : Bool) :
    ((words.drop 10).take 10 = ["ומחתמי", "חד", "מהנך", "סהדי", "וסופר", "בהדייהו", "ובעל", "לא", "אמר", "הכי"]) ∧
    (count57 a (!a) true = count57 true true false ∧ instructed57 a (!a) true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 20).take 10 = ["כיון", "דאמר", "מר", "כשר", "ולא", "תעשה", "כן", "בישראל", "לא", "שכיח"]) ∧
    (words.idxOf "כשר" < words.idxOf "ולא" ∧ words.idxOf "ולא" < words.idxOf "שכיח" ∧ words.idxOf "שכיח" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheScribeAndTheTwoNamedWitnesses
