import VerifiedTalmud.Catalog
/-! 38a:2. Only changes in position of the foreleg in the report transmitted by Rav Anan. -/
namespace Talmud.AnanDirectionContrast
open Catalog

def words : List String := ["מאי", "נינהו", "דברים", "שהמיתה", "עושה", "אמר", "רב", "ענן", "לדידי", "מפרשא", "לי", "מיניה", "דמר", "שמואל", "היתה", "ידה", "כפופה", "ופשטתה", "דבר", "שהמיתה", "עושה", "פשוטה", "וכפפה", "דברים", "שאין", "המיתה", "עושה"]

def named (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 6).take 2 = ["רב", "ענן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 2 = ["דמר", "שמואל"]) else
  false
def attributed (beganBent endedBent : Bool) := beganBent && !endedBent

theorem contrast :
    named «rav-anan» = true ∧
    named «shmuel-(amora)» = true ∧
    (words.drop 16).take 5 = ["כפופה", "ופשטתה", "דבר", "שהמיתה", "עושה"] ∧
    (words.drop 21).take 6 = ["פשוטה", "וכפפה", "דברים", "שאין", "המיתה", "עושה"] ∧
    (attributed true false = true ∧ attributed false true = false) := by
  decide

theorem direction (a b : Bool) :
    named «rav-anan» = true ∧
    named «shmuel-(amora)» = true ∧
    (words.drop 14).take 4 = ["היתה", "ידה", "כפופה", "ופשטתה"] ∧
    (words.drop 21).take 2 = ["פשוטה", "וכפפה"] ∧
    (a ≠ b → attributed a b ≠ attributed b a) := by
  cases a <;> cases b <;> decide

end Talmud.AnanDirectionContrast
