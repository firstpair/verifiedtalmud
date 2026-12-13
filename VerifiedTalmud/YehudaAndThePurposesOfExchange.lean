import VerifiedTalmud.Catalog
/-! 35b:5. Compare the unconditional ruling with Yehuda’s distinction between eating and drying. Only the purpose-sensitive reading gives different results in a mixed exchange. An exchange in which both decisions change identifies the two recipients as intending to dry the fruit. The order of the recipients is immaterial. -/
namespace Talmud.YehudaAndThePurposesOfExchange
open Catalog

def words : List String := ["ולאפוקי", "מהא", "דתנן", "המחליף", "פירות", "עם", "חבירו", "זה", "לאכול", "וזה", "לאכול", "זה", "לקצות", "וזה", "לקצות", "זה", "לאכול", "וזה", "לקצות", "חייב", "רבי", "יהודה", "אומר", "לאכול", "חייב", "לקצות", "פטור:"]

def tithed (restrictive eats : Bool) := !restrictive || eats

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (r a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["זה", "לאכול", "וזה", "לאכול"] ∧
     (words.drop 11).take 4 = ["זה", "לקצות", "וזה", "לקצות"] ∧
     (words.drop 23).take 4 = ["לאכול", "חייב", "לקצות", "פטור:"]) ∧
    (tithed r a ≠ tithed r b ↔ r = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 4 = ["המחליף", "פירות", "עם", "חבירו"] ∧
     (words.drop 15).take 5 = ["זה", "לאכול", "וזה", "לקצות", "חייב"] ∧
     (words.drop 20).take 3 = ["רבי", "יהודה", "אומר"]) ∧
    ((tithed false a ≠ tithed true a ∧ tithed false b ≠ tithed true b) ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YehudaAndThePurposesOfExchange
