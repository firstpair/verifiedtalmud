import VerifiedTalmud.Catalog
/-! 41a:7. “Better to sit as two than to sit as a widow”: a woman is content with any match. The arguments count those who sit together (two) against one sitting alone. ר"ל is read as Reish Lakish, as the paragraph itself explains. The prohibition of betrothing before seeing applies to the man. For the woman there is none, following Reish Lakish. The first flag marks the man, the second that he has seen her first. -/
namespace Talmud.BetterToSitAsTwo
open Catalog

def words : List String := ["אבל", "בהא", "איסורא", "לית", "בה", "כדר\"ל", "דאמר", "ר\"ל", "טב", "למיתב", "טן", "דו", "מלמיתב", "ארמלו"]

abbrev better (together alone : Nat) : Bool := decide (together > alone)
abbrev prohibited (isMan seesFirst : Bool) : Bool := isMan && !seesFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 1 = ["כדר\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 6 = ["טב", "למיתב", "טן", "דו", "מלמיתב", "ארמלו"]) ∧
    (better 2 1 = true ∧ better 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 5 = ["אבל", "בהא", "איסורא", "לית", "בה"]) ∧
    (prohibited false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BetterToSitAsTwo
