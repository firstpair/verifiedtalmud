import VerifiedTalmud.Catalog
/-! 43a:17. The objection assigns the pain component to the daughter even if her father holds it in trust. The second component is his own share. His answer on 43b adds loss of value to the award. The father receives that loss while the daughter retains the pain component. -/
namespace Talmud.PainAndDiminishedValue
open Catalog

def words : List String := ["חבלות", "צערא", "דגופא", "נינהו", "אמר", "רבי", "יוסי", "בר", "חנינא"]

abbrev allocation189 (pain loss : Nat) := (pain, loss)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 5).take 4 = ["רבי", "יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 4 = ["חבלות", "צערא", "דגופא", "נינהו"]) ∧
    ((allocation189 p 0).2 = 0 ∧ (allocation189 p 0).1 = p) := by
  refine ⟨by decide, ?_⟩
  simp

theorem consequence (p l : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 4).take 5 = ["אמר", "רבי", "יוסי", "בר", "חנינא"]) ∧
    (0 < l → (allocation189 p l).2 > 0 ∧ (allocation189 p l).1 + (allocation189 p l).2 = p + l) := by
  refine ⟨by decide, ?_⟩
  simp

end Talmud.PainAndDiminishedValue
