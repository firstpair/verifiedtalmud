import VerifiedTalmud.Catalog
/-! 124a:20. Codes: 0 Beit Shammai, 1 Beit Hillel. One mishna follows each school, so there is no contradiction. Rav Pappa; anyone the model marks as resolving it is he. -/
namespace Talmud.RavPappaAssignsTheMishnayot
open Catalog

def words : List String := ["אלא", "אמר", "רב", "פפא", "לא", "קשיא", "הא", "בית", "שמאי", "הא", "בית", "הלל", "דתנן", "בית", "שמאי", "אומרים"]

abbrev source (firstMishna : Bool) : Nat := if firstMishna then 0 else 1
abbrev resolves (p : Person) : Bool := decide (p = «rav-pappa»)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 6).take 6 = ["הא", "בית", "שמאי", "הא", "בית", "הלל"]) ∧
    (source true = 0 ∧ source false = 1 ∧ source true ≠ source false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 6 = ["אלא", "אמר", "רב", "פפא", "לא", "קשיא"]) ∧
    (∀ p : Person, resolves p = true → p = «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavPappaAssignsTheMishnayot
