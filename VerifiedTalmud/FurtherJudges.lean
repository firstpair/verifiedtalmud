import VerifiedTalmud.Catalog
/-! 4b:2. The two readings of the judicial plural. Begin with the three judges already counted in the argument. -/
namespace Talmud.FurtherJudges
open Catalog

def words : List String := ["אלא", "דכ\"ע", "יש", "אם", "למקרא", "ורבי", "ורבנן", "בהא", "קמיפלגי", "רבי", "סבר", "(שמות", "כב,", "ח)", "ירשיעון", "אלהים", "אחריני", "ורבנן", "סברי", "ירשיעון", "דהאיך", "והאי"]

def panel (additional : Bool) (base : Nat) := if additional then base + 2 else base

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 2 = ["רבי", "סבר"]) else
  false

theorem totals  :
    (inPassage «rabi» = true ∧
     (words.drop 14).take 3 = ["ירשיעון", "אלהים", "אחריני"] ∧
     (words.drop 19).take 3 = ["ירשיעון", "דהאיך", "והאי"]) ∧
    (panel true 3 = 5 ∧ panel false 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem increment (k : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 4 = ["דכ\"ע", "יש", "אם", "למקרא"] ∧
     (words.drop 5).take 4 = ["ורבי", "ורבנן", "בהא", "קמיפלגי"]) ∧
    (panel true k - panel false k = 2) := by
  refine ⟨by decide, ?_⟩
  simp [panel]

end Talmud.FurtherJudges
