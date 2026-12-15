import VerifiedTalmud.Catalog
/-! 19a:19. He asks about hair between the garment and skin. Counting it as part of the body removes this particular interposition wherever the hair lies. Only when the hair lies between garment and skin. The dilemma remains open. -/
namespace Talmud.HairInsideThePriestlyVestment
open Catalog

def words : List String := ["בעי", "מר", "בר", "רב", "אשי", "יצא", "שערו", "בבגדו", "מהו", "שערו", "כגופו", "דמי", "או", "לאו", "כגופו", "דמי"]

abbrev interposes (between countsAsBody : Bool) := between && !countsAsBody

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 1).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 0).take 9 = ["בעי", "מר", "בר", "רב", "אשי", "יצא", "שערו", "בבגדו", "מהו"]) ∧
    (interposes b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 9).take 7 = ["שערו", "כגופו", "דמי", "או", "לאו", "כגופו", "דמי"]) ∧
    (interposes b true ≠ interposes b false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HairInsideThePriestlyVestment
