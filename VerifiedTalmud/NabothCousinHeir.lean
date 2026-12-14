import VerifiedTalmud.Catalog
/-! 48b:9. A true flag means sons of the deceased survive. The reply says that he and his sons were killed. The objection assumes surviving sons. -/
namespace Talmud.NabothCousinHeir
open Catalog

def words : List String := ["אמר", "להן", "בן", "אחי", "אביו", "היה", "וראוי", "ליורשו", "היה", "והלא", "הרבה", "בנים", "היו", "לו", "אמר", "להן", "אותו", "ואת", "בניו", "הרג", "שנא'", "(מלכים", "ב", "ט,", "כו)", "אם", "לא", "את", "דמי", "נבות", "ואת", "דמי", "בניו", "ראיתי", "ורבנן", "ההוא", "בנים", "הראוין", "לצאת", "ממנו"]

abbrev cousinInherits (sonsAlive : Bool) := !sonsAlive

def inPassage (p : Person) : Bool :=
  if p = «navot» then decide ((words.drop 29).take 1 = ["נבות"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «navot» = true ∧
     (words.drop 2).take 7 = ["בן", "אחי", "אביו", "היה", "וראוי", "ליורשו", "היה"] ∧
     (words.drop 16).take 4 = ["אותו", "ואת", "בניו", "הרג"]) ∧
    (cousinInherits s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «navot» = true ∧
     (words.drop 9).take 5 = ["והלא", "הרבה", "בנים", "היו", "לו"]) ∧
    (cousinInherits true = false ∧ (cousinInherits s = false ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NabothCousinHeir
