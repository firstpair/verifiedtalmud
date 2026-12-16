import VerifiedTalmud.Catalog
/-! 46a:7. The question introduces the next paragraph. Both answers include the invitation to bless. On the longer reading the first blessing of Grace is included too. This question itself selects neither answer. -/
namespace Talmud.ExtentOfTheInvitation
open Catalog

def words : List String := ["עד", "היכן", "ברכת", "הזמון"]

abbrev covered552 (longReading firstBlessing : Bool) := !firstBlessing || longReading

theorem textualCase (l : Bool) :
    ((words.drop 0).take 2 = ["עד", "היכן"]) ∧
    (covered552 l false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (b : Bool) :
    ((words.drop 2).take 2 = ["ברכת", "הזמון"]) ∧
    (covered552 false b ≠ covered552 true b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ExtentOfTheInvitation
