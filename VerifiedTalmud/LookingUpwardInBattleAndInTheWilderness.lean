import VerifiedTalmud.Catalog
/-! 29a:6–7. The flags mark Israel looking upward and subjugating their hearts to their Father in Heaven; then they prevailed, and otherwise they fell. Moses’ raised hands only directed their gaze. The first flag marks a person bitten, the second looking upward with a subjugated heart; healing came from that, not from the serpent. -/
namespace Talmud.LookingUpwardInBattleAndInTheWilderness
open Catalog

def paragraph6 : List String := ["מתני׳", "(שמות", "יז,", "יא)", "והיה", "כאשר", "ירים", "משה", "ידו", "וגבר", "ישראל", "וגו'", "וכי", "ידיו", "של", "משה", "עושות", "מלחמה", "או", "שוברות", "מלחמה", "אלא", "לומר", "לך", "כל", "זמן", "שהיו", "ישראל", "מסתכלין", "כלפי", "מעלה", "ומשעבדין", "את", "לבם", "לאביהם", "שבשמים", "היו", "מתגברים", "ואם", "לאו", "היו", "נופלים"]
def paragraph7 : List String := ["כיוצא", "בדבר", "אתה", "אומר", "(במדבר", "כא,", "ח)", "עשה", "לך", "שרף", "ושים", "אותו", "על", "נס", "והיה", "כל", "הנשוך", "וראה", "אותו", "וחי", "וכי", "נחש", "ממית", "או", "נחש", "מחיה", "אלא", "בזמן", "שישראל", "מסתכלין", "כלפי", "מעלה", "ומשעבדין", "את", "לבם", "לאביהם", "שבשמים", "היו", "מתרפאין", "ואם", "לאו", "היו", "נימוקים"]

def words : List String := paragraph6 ++ paragraph7
abbrev prevailed (lookedUpward heartsSubjugated : Bool) := lookedUpward && heartsSubjugated
abbrev lived (bitten lookedUpward : Bool) := !bitten || lookedUpward

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 6).take 2 = ["ירים", "משה"]) else
  false

theorem textualCase (s l : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 24).take 14 = ["כל", "זמן", "שהיו", "ישראל", "מסתכלין", "כלפי", "מעלה", "ומשעבדין", "את", "לבם", "לאביהם", "שבשמים", "היו", "מתגברים"]) ∧
    (prevailed true true = true ∧ prevailed false s = false ∧ prevailed l false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (u : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 62).take 6 = ["וכי", "נחש", "ממית", "או", "נחש", "מחיה"]) ∧
    (lived true true = true ∧ lived true false = false ∧ lived false u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.LookingUpwardInBattleAndInTheWilderness
