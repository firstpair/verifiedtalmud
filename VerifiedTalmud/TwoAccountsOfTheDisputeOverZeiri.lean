import VerifiedTalmud.Catalog
/-! 20a:12–13. The argument distinguishes received teaching from personal reasoning. The second account makes acceptance common. Use whole-month bounds as a simplified illustration of crossing the year boundary. -/
namespace Talmud.TwoAccountsOfTheDisputeOverZeiri
open Catalog

def paragraph12 : List String := ["לגמריה", "אית", "ליה", "דזעירי", "לסבריה", "לית", "ליה", "דזעירי"]
def paragraph13 : List String := ["ואיבעית", "אימא", "דכולי", "עלמא", "אית", "להו", "דזעירי", "והכא", "ביולדת", "למקוטעין", "קמיפלגי"]

def words : List String := paragraph12 ++ paragraph13
abbrev first55 (received : Bool) := received
abbrev second55 (_received : Bool) := true
abbrev fits55 (start months : Nat) := start + months ≤ 12

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 3).take 1 = ["דזעירי"]) else
  false

theorem textualCase  :
    (inPassage «zeiri» = true ∧
     (words.drop 0).take 8 = ["לגמריה", "אית", "ליה", "דזעירי", "לסבריה", "לית", "ליה", "דזעירי"]) ∧
    (first55 true ≠ first55 false ∧ second55 true = second55 false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Nat) :
    (inPassage «zeiri» = true ∧
     (words.drop 10).take 9 = ["דכולי", "עלמא", "אית", "להו", "דזעירי", "והכא", "ביולדת", "למקוטעין", "קמיפלגי"]) ∧
    ((fits55 s 4 ∧ ¬ fits55 s 5) ↔ s = 8) := by
  refine ⟨by decide, ?_⟩
  unfold fits55
  omega

end Talmud.TwoAccountsOfTheDisputeOverZeiri
