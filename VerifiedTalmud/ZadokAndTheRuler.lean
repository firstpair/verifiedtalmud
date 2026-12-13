import VerifiedTalmud.Catalog
/-! 21a:1. Under the analogy with Zadok, equal totals divided equally between the officeholder and the remaining group yield identical personal shares for both offices. If shares are counted only in whole units, no odd total can realize the equal halves in the analogy. -/
namespace Talmud.ZadokAndTheRuler
open Catalog

def words : List String := ["(דברי", "הימים", "א", "כט,", "כב)", "וימשחו", "לה'", "לנגיד", "ולצדוק", "מקיש", "נגיד", "לצדוק", "מה", "צדוק", "מחצה", "לו", "ומחצה", "לאחיו", "אף", "נגיד", "מחצה", "לו", "ומחצה", "לאחיו"]

def division (total own rest : Nat) := total = own + rest ∧ own = rest

def inPassage (p : Person) : Bool :=
  if p = «zadok-the-priest» then decide ((words.drop 11).take 1 = ["לצדוק"]) else
  false

theorem textualCase (n z a k b : Nat) :
    (inPassage «zadok-the-priest» = true ∧
     (words.drop 12).take 6 = ["מה", "צדוק", "מחצה", "לו", "ומחצה", "לאחיו"] ∧
     (words.drop 18).take 6 = ["אף", "נגיד", "מחצה", "לו", "ומחצה", "לאחיו"]) ∧
    (division n z a → division n k b → z = k ∧ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold division
  omega

theorem consequence (m a b : Nat) :
    (inPassage «zadok-the-priest» = true ∧
     (words.drop 9).take 3 = ["מקיש", "נגיד", "לצדוק"] ∧
     (words.drop 14).take 4 = ["מחצה", "לו", "ומחצה", "לאחיו"]) ∧
    (¬division (2*m+1) a b) := by
  refine ⟨by decide, ?_⟩
  unfold division
  omega

end Talmud.ZadokAndTheRuler
