import VerifiedTalmud.Catalog
/-! 37a:15–16. Rav Pappa; anyone the model marks as resolving it is he. Beit Shammai forbid, as these are not for food; Beit Hillel permit; the flags mark Beit Hillel’s view and a need for food. -/
namespace Talmud.RavPappaOnBeitShammaisCarrying
open Catalog

def paragraph15 : List String := ["אלא", "אמר", "רב", "פפא", "לא", "קשיא", "הא", "בית", "שמאי", "הא", "בית", "הלל"]
def paragraph16 : List String := ["דתנן", "ב\"ש", "אומרים", "אין", "מוציאין", "לא", "את", "הקטן", "ולא", "את", "הלולב", "ולא", "את", "ספר", "תורה", "לרה\"ר", "וב\"ה", "מתירין"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayCarry (hillelView forFood : Bool) : Bool := hillelView || forFood
abbrev resolver (p : Person) : Bool := decide (p = «rav-pappa»)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 6).take 6 = ["הא", "בית", "שמאי", "הא", "בית", "הלל"]) ∧
    (∀ p : Person, resolver p = true → p = «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 15).take 8 = ["אין", "מוציאין", "לא", "את", "הקטן", "ולא", "את", "הלולב"]) ∧
    (mayCarry false false = false ∧ mayCarry true f = true ∧ mayCarry false true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RavPappaOnBeitShammaisCarrying
