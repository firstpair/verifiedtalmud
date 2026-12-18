import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NursingInterval
open Catalog

/- SOURCE: Niddah 9a:8–10.
MODELING: Use completed months for the ritual time rule in the baraita. Nursing continuity and the first twenty-four months are independent tests. Judah represents the shared view with Yose and Simeon. -/

def presentOnly (p : Person) (nursing : Prop) (months : Nat) :=
 (p=«rabbi-meir» ∧ (nursing)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (months<24))

def attribution9 : List String := ["רבי", "יהודה", "ורבי", "יוסי", "ורבי", "שמעון", "אומרים", "דיין", "שעתן", "כל", "עשרים", "וארבע", "חדש", "לפיכך", "אם", "היתה", "מניקתו", "ארבע", "וחמש", "שנים", "מטמאה", "מעת", "לעת", "ומפקידה", "לפקידה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution9.drop 2).take 2 = ["ורבי", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((attribution9.drop 4).take 2 = ["ורבי", "שמעון"]) else
  false

theorem contrast (nursing : Prop) (months : Nat) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (presentOnly «rabbi-yehudah-b-ilai» nursing months ∧ ¬presentOnly «rabbi-meir» nursing months ↔ ¬nursing ∧ months<24) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold presentOnly; grind

theorem intersection (nursing : Prop) (months : Nat) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (presentOnly «rabbi-meir» nursing months ∧ ¬presentOnly «rabbi-yehudah-b-ilai» nursing months ↔ nursing ∧ 24≤months) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold presentOnly; grind

end Talmud.NursingInterval
