import VerifiedTalmud.Catalog
/-! 101b:7–8. He takes it together with its surrounding soil, and likewise for two; the flags mark the find and the usual lying position. The Gemara answers as Rav Sheisha son of Rav Idi said: the niches are for non-viable infants; anyone the model marks as giving that answer is he. -/
namespace Talmud.CorpseFoundLyingInTheUsualManner
open Catalog

def paragraph7 : List String := ["ואי", "בעית", "אימא", "כדאמר", "רב", "שישא", "בריה", "דרב", "אידי", "בניפלי", "הכא", "נמי", "בניפלי"]
def paragraph8 : List String := ["תנן", "התם", "המוצא", "מת", "מושכב", "כדרכו", "נוטלו", "ואת", "תפוסתו", "שנים", "נוטלן", "ואת", "תפוסתן"]

def words : List String := paragraph7 ++ paragraph8
abbrev takesSoil (found lyingUsual : Bool) : Bool := found && lyingUsual
abbrev answers (p : Person) : Bool := decide (p = «rav-shesha-b-rav-idi»)

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 4).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 15).take 7 = ["המוצא", "מת", "מושכב", "כדרכו", "נוטלו", "ואת", "תפוסתו"]) ∧
    (takesSoil true true = true ∧ takesSoil f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 3).take 7 = ["כדאמר", "רב", "שישא", "בריה", "דרב", "אידי", "בניפלי"]) ∧
    (∀ p : Person, answers p = true → p = «rav-shesha-b-rav-idi») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.CorpseFoundLyingInTheUsualManner
