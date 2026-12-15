import VerifiedTalmud.Catalog
/-! 40b:18. The flags mark that a claim of a hundred dinars was made and that the defendant denied all of it. The mishna exempts him from a Torah oath; Rav Naḥman adds the rabbinic heisset oath in that case. The flags mark that a person makes a claim and that he has some basis against the other. The presumption is that nobody claims without a basis, so a claim without basis is ruled out. -/
namespace Talmud.HeissetOathOnFullDenial
open Catalog

def words : List String := ["מנה", "לי", "בידך", "אין", "לך", "בידי", "פטור:", "אמר", "רב", "נחמן", "ומשביעין", "אותו", "שבועת", "היסת", "מאי", "טעמא", "חזקה", "אין", "אדם", "תובע", "אלא", "אם", "כן", "יש", "לו", "עליו"]

abbrev heissetOath (claimed deniedAll : Bool) : Bool := claimed && deniedAll
abbrev claimPresumed (claims hasBasis : Bool) : Bool := !claims || hasBasis

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 1 = ["נחמן"]) else
  false

theorem textualCase (c d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 10).take 4 = ["ומשביעין", "אותו", "שבועת", "היסת"]) ∧
    (heissetOath c d = true ↔ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (c b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 10 = ["חזקה", "אין", "אדם", "תובע", "אלא", "אם", "כן", "יש", "לו", "עליו"]) ∧
    (claimPresumed c b = false ↔ c = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

end Talmud.HeissetOathOnFullDenial
