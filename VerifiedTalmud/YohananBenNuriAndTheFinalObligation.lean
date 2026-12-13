import VerifiedTalmud.Catalog
/-! 8a:18. For a nonempty series of definite obligations, the final one prescribed by Rabbi Yoḥanan ben Nuri always belongs to Rabbi Akiva’s broader set of choices. The broader rule adds a choice other than the last exactly when there are at least two definite obligations. -/
namespace Talmud.YohananBenNuriAndTheFinalObligation
open Catalog

def words : List String := ["ר'", "יוחנן", "בן", "נורי", "אומר", "על", "ודאי", "תאמר", "על", "האחרונה", "ותפטר", "של", "ספק", "אם", "יש", "ודאי", "ביניהן", "תאמר", "על", "הודאי", "ותפטר", "ואם", "לאו", "תאמר", "על", "אחד", "מהן", "ותפטר", "ר\"ע", "אומר", "בין", "על", "הודאי", "בין", "על", "הספק", "תאמר", "על", "אחת", "מהן", "ותפטר"]

def choice (n i : Nat) := 1 ≤ i ∧ i ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 1).take 3 = ["יוחנן", "בן", "נורי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 28).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 6 = ["על", "ודאי", "תאמר", "על", "האחרונה", "ותפטר"] ∧
     (words.drop 36).take 5 = ["תאמר", "על", "אחת", "מהן", "ותפטר"]) ∧
    (choice n n ↔ n > 0) := by
  refine ⟨by decide, ?_⟩
  unfold choice
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 30).take 11 = ["בין", "על", "הודאי", "בין", "על", "הספק", "תאמר", "על", "אחת", "מהן", "ותפטר"]) ∧
    ((∃ i, choice n i ∧ i ≠ n) ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold choice
  constructor
  · rintro ⟨i,hi,hn⟩; omega
  · intro h; exact ⟨1,by omega,by omega⟩

end Talmud.YohananBenNuriAndTheFinalObligation
