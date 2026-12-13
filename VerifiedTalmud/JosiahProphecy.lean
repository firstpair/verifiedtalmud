import VerifiedTalmud.Catalog
/-! 50a:1–3. OBJECTION The prophecy names the house of David. The Sages distinguish a named house from a specified branch. A possible reading does not change the received genealogy. -/
namespace Talmud.JosiahProphecy
open Catalog

def passage : List String := ["הנה", "בן", "נולד", "לבית", "דוד", "יאשיהו", "שמו", "ועדיין", "לא", "נולד", "מנשה"]

def identify (s : String) : Option Person :=
  if s = "דוד" then some «king-david» else if s = "יאשיהו" then some «josiah» else
  if s = "מנשה" then some «menasseh-(king-of-judah)» else if s = "חזקיה" then some «hezekiah» else none

theorem citation :
    (passage.take 7).filterMap identify = [«king-david»,«josiah»] ∧
    (passage.drop 7).filterMap identify = [«menasseh-(king-of-judah)»] ∧
    «hezekiah» ∉ passage.filterMap identify := by decide

def branchReading (house child : Person) (branch : Option Person) :=
  house = «king-david» ∧ child = «josiah» ∧ (branch = some «hezekiah» ∨ branch = none)

theorem underdetermination :
    branchReading «king-david» «josiah» (some «hezekiah») ∧ branchReading «king-david» «josiah» none ∧
    ¬ (∀ b, branchReading «king-david» «josiah» b → b = some «hezekiah») := by
  refine ⟨by simp [branchReading],by simp [branchReading],?_⟩
  intro h
  have := h none (by simp [branchReading])
  contradiction

def restored (p : Person) (years : Nat) := if p = «rabbi-akiva» then years+15 else years

theorem ceiling (n allotted : Nat) :
    restored «rabbi-akiva» n ≤ allotted ↔ n ≤ allotted ∧ 15 ≤ allotted-n := by
  simp [restored]; omega

end Talmud.JosiahProphecy
