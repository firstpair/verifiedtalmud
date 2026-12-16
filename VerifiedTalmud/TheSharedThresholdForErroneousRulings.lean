import VerifiedTalmud.Catalog
/-! 8a:4. Given a ruling, both the intentional and inadvertent consequences are required for this threshold. The Mishnah applies it also to the anointed priest. Passing it alone does not establish liability. The repeated condition still requires an actual ruling even with the two specified consequences. -/
namespace Talmud.TheSharedThresholdForErroneousRulings
open Catalog

def words : List String := ["מתני׳", "אין", "בית", "דין", "חייבין", "עד", "שיורו", "בדבר", "שזדונו", "כרת", "ושגגתו", "חטאת", "וכן", "המשיח", "ולא", "בעבודת", "כוכבים", "עד", "שיורו", "על", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת:"]

abbrev threshold124 (ruling karet offering : Bool) := ruling && karet && offering

theorem textualCase (k o : Bool) :
    ((words.drop 1).take 13 = ["אין", "בית", "דין", "חייבין", "עד", "שיורו", "בדבר", "שזדונו", "כרת", "ושגגתו", "חטאת", "וכן", "המשיח"]) ∧
    (threshold124 true k o = true ↔ k = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases o <;> decide

theorem consequence (k o : Bool) :
    ((words.drop 14).take 11 = ["ולא", "בעבודת", "כוכבים", "עד", "שיורו", "על", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת:"]) ∧
    (threshold124 false k o = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases o <;> decide

end Talmud.TheSharedThresholdForErroneousRulings
