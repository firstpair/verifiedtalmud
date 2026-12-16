import VerifiedTalmud.Catalog
/-! 45b:12. The first disqualification concerns a forbidden marriage and requires a vow against benefit. An unrelated pledge leaves this bar in place. The second requires accepting avoidance of corpse impurity. Considering only these two bars, both corresponding undertakings are required. -/
namespace Talmud.DistinctUndertakingsForPriestlyService
open Catalog

def words : List String := ["והנושא", "נשים", "בעבירה", "פסול", "עד", "שידירנה", "הנאה", "והמטמא", "למתים", "פסול", "עד", "שיקבל", "עליו", "שלא", "יהא", "מטמא", "למתים:"]

abbrev pending115 (marriage vow contact pledge : Bool) := (marriage && !vow) || (contact && !pledge)

theorem textualCase (c p : Bool) :
    ((words.drop 0).take 7 = ["והנושא", "נשים", "בעבירה", "פסול", "עד", "שידירנה", "הנאה"]) ∧
    (pending115 true false c p = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence (v p : Bool) :
    ((words.drop 7).take 10 = ["והמטמא", "למתים", "פסול", "עד", "שיקבל", "עליו", "שלא", "יהא", "מטמא", "למתים:"]) ∧
    (pending115 true v true p = false ↔ v = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

end Talmud.DistinctUndertakingsForPriestlyService
