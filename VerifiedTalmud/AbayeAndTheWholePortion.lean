import VerifiedTalmud.Catalog
/-! 12b:2–3. Hold the offering fixed and use an olive’s bulk as the minimum in the first view. A quantity reaching that minimum while short of the whole exists precisely when the whole is larger. In common discrete units, if two successive portions straddle the end of the disagreement, the larger must equal the whole. -/
namespace Talmud.AbayeAndTheWholePortion
open Catalog

def paragraph2 : List String := ["א\"ל", "אביי", "לא", "הא", "מני", "ר\"א", "היא", "דתנן", "הקומץ", "והלבונה", "והקטרת", "ומנחת", "כהנים", "ומנחת", "כהן", "משיח", "ומנחת", "נסכים", "שהקריב", "מאחת", "מהן", "כזית", "בחוץ", "חייב", "ורבי", "אלעזר", "פוטר", "עד", "שיקריב", "את", "כולו"]
def paragraph3 : List String := ["כיון", "דבהקטרת", "קמיצה", "לא", "מתני", "ליה", "או", "כזית", "מקומצה", "בחוץ", "בשירים", "נמי", "לא", "מתני", "ליה", "או", "כזית"]

def words : List String := paragraph2 ++ paragraph3
abbrev split (whole part minimum : Nat) := minimum ≤ part ∧ part < whole

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 25).take 1 = ["אלעזר"]) else
  false

theorem textualCase (m n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 19).take 5 = ["מאחת", "מהן", "כזית", "בחוץ", "חייב"] ∧
     (words.drop 24).take 7 = ["ורבי", "אלעזר", "פוטר", "עד", "שיקריב", "את", "כולו"]) ∧
    ((∃ p, split n p m) ↔ m < n) := by
  refine ⟨by decide, ?_⟩
  unfold split; constructor
  · rintro ⟨p,h⟩; omega
  · intro h; exact ⟨m, by omega⟩

theorem consequence (n p m : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 27).take 4 = ["עד", "שיקריב", "את", "כולו"] ∧
     (words.drop 41).take 7 = ["בשירים", "נמי", "לא", "מתני", "ליה", "או", "כזית"]) ∧
    (split n p m → ¬ split n (p+1) m → n = p+1) := by
  refine ⟨by decide, ?_⟩
  unfold split
  omega

end Talmud.AbayeAndTheWholePortion
