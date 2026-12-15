import VerifiedTalmud.Catalog
/-! 32a:6. The flags mark that the father throws the purse into the sea and that the son humiliates him. One honors him even when the purse is thrown into the sea before him, and does not humiliate him. Plain ר"א is taken as Rabbi Eliezer ben Hyrcanus, to whom the parallel question on 31a is put. The flags mark that the honor is paid from the father’s money and that the son is fit to inherit. Even then the son cares, since the purse would have come to him as heir. -/
namespace Talmud.PurseThrownIntoTheSea
open Catalog

def words : List String := ["ת\"ש", "שאלו", "את", "ר\"א", "עד", "היכן", "כיבוד", "אב", "ואם", "אמר", "להם", "כדי", "שיטול", "ארנקי", "ויזרקנו", "לים", "בפניו", "ואינו", "מכלימו", "ואי", "אמרת", "משל", "אב", "מאי", "נפקא", "לי'", "מיניה", "בראוי", "ליורשו"]

abbrev honorsParent (p : Person) (purseThrown shamesFather : Bool) : Bool := decide (p = «rabbi-eliezer-b-hyrcanus») && purseThrown && !shamesFather
abbrev sonCares (fathersMoney heirEntitled : Bool) : Bool := !fathersMoney || heirEntitled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 1 = ["ר\"א"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 8 = ["כדי", "שיטול", "ארנקי", "ויזרקנו", "לים", "בפניו", "ואינו", "מכלימו"]) ∧
    (honorsParent «rabbi-eliezer-b-hyrcanus» t s = true ↔ t = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (f h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 10 = ["ואי", "אמרת", "משל", "אב", "מאי", "נפקא", "לי'", "מיניה", "בראוי", "ליורשו"]) ∧
    (sonCares f h = true ↔ f = false ∨ h = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

end Talmud.PurseThrownIntoTheSea
