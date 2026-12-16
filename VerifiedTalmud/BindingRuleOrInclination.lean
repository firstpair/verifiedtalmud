import VerifiedTalmud.Catalog
/-! 84b:7. On this alternative Rabbi Tarfon is Rabbi Akiva’s colleague. Both Reish Lakish and Rabbi Yohanan favor Rabbi Akiva initially. The second field concerns reversal. Reish Lakish treats the rule as binding. Rabbi Yohanan’s preference alone does not undo a contrary judgment. -/
namespace Talmud.BindingRuleOrInclination
open Catalog

def words : List String := ["ואיבעית", "אימא", "דכולי", "עלמא", "חבירו", "הוה", "והכא", "בהא", "קמיפלגי", "מר", "סבר", "הלכה", "איתמר", "ומר", "סבר", "מטין", "איתמר"]

abbrev decision666 (binding contrary : Bool) := (true,binding && contrary)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 2 = ["מר", "סבר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["ומר", "סבר"]) else
  false

theorem textualCase (b c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 4 = ["דכולי", "עלמא", "חבירו", "הוה"] ∧
     (words.drop 9).take 4 = ["מר", "סבר", "הלכה", "איתמר"]) ∧
    ((decision666 b c).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 4 = ["ומר", "סבר", "מטין", "איתמר"]) ∧
    (decision666 true c ≠ decision666 false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BindingRuleOrInclination
