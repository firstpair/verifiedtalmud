import VerifiedTalmud.Catalog
/-! 40b:8–9. The prohibition applies to the inner court. The two-court model tests only this restriction. -/
namespace Talmud.CourtSeating
open Catalog

def words : List String := ["אין", "ישיבה", "בעזרה", "אלא", "למלכי", "בית", "דוד", "בלבד"]

inductive Court where | inner | women deriving DecidableEq
abbrev fits (ancestor : Person) (royal : Bool) (c : Court) : Prop :=
  c = .women ∨ (ancestor = «king-david» ∧ royal = true)
def resolution (p : Person) : Option Court := if p = «rav-chisda» then some .women else none
theorem locate (c : Court) : fits «king-david» false c ↔ resolution «rav-chisda» = some c := by
  cases c <;> decide
theorem noLocation (c : Court) : fits «king-david» true c := by cases c <;> decide
theorem exceptionText : words.take 8 = ["אין","ישיבה","בעזרה","אלא","למלכי","בית","דוד","בלבד"] ∧
    (fits «king-david» true .inner ∧ ¬ fits «king-david» false .inner) := by decide

end Talmud.CourtSeating
