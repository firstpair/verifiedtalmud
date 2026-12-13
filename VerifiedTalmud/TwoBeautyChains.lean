import VerifiedTalmud.Catalog
/-! 58a:6–7. Extract the two named sequences ending at Adam. In the first extract distinguish the comparison’s subject from the common noun in the simile. -/
namespace Talmud.TwoBeautyChains
open Catalog

def similes : List String := ["שרה", "בפני", "חוה", "כקוף", "בפני", "אדם", "חוה", "בפני", "אדם"]
def echoes : List String := ["אבהו", "שופריה", "דר'", "אבהו", "מעין", "שופריה", "דיעקב", "אבינו", "שופריה", "דיעקב", "אבינו", "מעין", "שופריה", "דאדם", "הראשון"]

def first (x : String) : Option Person :=
  if x = "שרה" then some «sarah» else if x = "חוה" then some «eve» else
  if x = "אדם" then some «adam» else none
def second (x : String) : Option Person :=
  if x = "אבהו" then some «rabbi-abahu» else if x = "דיעקב" then some «jacob» else
  if x = "דאדם" then some «adam» else none
def a := [similes[0]?,similes[2]?,similes[8]?].filterMap (·.bind first)
def b := [echoes[0]?,echoes[6]?,echoes[13]?].filterMap (·.bind second)
theorem readBoth : a = [«sarah»,«eve»,«adam»] ∧ b = [«rabbi-abahu»,«jacob»,«adam»] := by decide
theorem meeting (p : Person) : (p ∈ a ∧ p ∈ b) ↔ p = «adam» := by
  rw [readBoth.1,readBoth.2]
  have h : «sarah» ≠ «rabbi-abahu» := by decide
  have i : «sarah» ≠ «jacob» := by decide
  have j : «eve» ≠ «rabbi-abahu» := by decide
  have k : «eve» ≠ «jacob» := by decide
  simp only [List.mem_cons,List.not_mem_nil]
  grind
theorem entry : a[1]? = some «eve» ∧ b[1]? = some «jacob» ∧ a.getLast? = some «adam» ∧ b.getLast? = some «adam» := by decide

end Talmud.TwoBeautyChains
