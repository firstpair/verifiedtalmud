import VerifiedTalmud.Catalog
/-! 77b:17–18. The flags mark a High Priest and the four statuses of the woman. Each prohibition is counted separately: four for a High Priest, three for a common priest, for whom a widow is permitted. The first flag marks a forbidden union, the second a prohibition addressed specifically to priests. Only a priestly prohibition makes her a ḥalala. -/
namespace Talmud.PriestlyLashesAndProfanedOffspring
open Catalog

def paragraph17 : List String := ["פשיטא", "מיגרע", "גרעה", "אלא", "כשם", "שחלוקה", "גרושה", "מזונה", "וחללה", "בכהן", "הדיוט", "כך", "אלמנה", "חלוקה", "מגרושה", "וחללה", "זונה", "בכהן", "גדול"]
def paragraph18 : List String := ["חללה", "למה", "נאמרה", "אין", "חללה", "אלא", "מאיסור", "כהונה", "זונה", "למה", "נאמרה", "נאמר", "כאן", "זונה", "ונאמר", "להלן", "זונה", "מה", "כאן", "זרעו", "חולין", "אף", "להלן", "זרעו", "חולין"]

def words : List String := paragraph17 ++ paragraph18
abbrev lashes (high widow divorcee halala zona : Bool) : Nat := (if high && widow then 1 else 0) + (if divorcee then 1 else 0) + (if halala then 1 else 0) + (if zona then 1 else 0)
abbrev makesHalala (forbidden priestlyProhibition : Bool) : Bool := forbidden && priestlyProhibition

theorem textualCase (w : Bool) :
    ((words.drop 11).take 8 = ["כך", "אלמנה", "חלוקה", "מגרושה", "וחללה", "זונה", "בכהן", "גדול"]) ∧
    (lashes true true true true true = 4 ∧ lashes false w true true true = 3) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f : Bool) :
    ((words.drop 22).take 5 = ["אין", "חללה", "אלא", "מאיסור", "כהונה"]) ∧
    (makesHalala true false = false ∧ makesHalala f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PriestlyLashesAndProfanedOffspring
