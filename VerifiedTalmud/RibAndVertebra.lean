import VerifiedTalmud.Catalog
/-! 52a:8–9. Count uprooted ribs and uprooted vertebrae. Rav Kahana and Rav Asi ask about this case. The stated rule needs a vertebra, so it does not reach their case. -/
namespace Talmud.RibAndVertebra
open Catalog

def paragraph8 : List String := ["אמר", "רב", "נעקרה", "צלע", "וחוליא", "עמה", "טרפה", "אמרי", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב", "נעקרה", "צלע", "מכאן", "וצלע", "מכאן", "וחוליא", "קיימת", "מהו", "אמר", "להו", "גיסטרא", "קאמריתו"]
def paragraph9 : List String := ["והא", "רב", "נמי", "גיסטרא", "קאמר", "כי", "קאמר", "רב", "צלע", "בלא", "חוליא"]

def words : List String := paragraph8 ++ paragraph9
abbrev tereifa (ribs vertebra : Nat) : Bool := decide (1 ≤ ribs ∧ 1 ≤ vertebra)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «rav-assi» then decide ((words.drop 12).take 1 = ["אסי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 2).take 5 = ["נעקרה", "צלע", "וחוליא", "עמה", "טרפה"]) ∧
    (tereifa 1 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 15).take 7 = ["צלע", "מכאן", "וצלע", "מכאן", "וחוליא", "קיימת", "מהו"] ∧
     (words.drop 31).take 6 = ["כי", "קאמר", "רב", "צלע", "בלא", "חוליא"]) ∧
    (tereifa 2 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RibAndVertebra
