import VerifiedTalmud.Catalog
/-! 106b:18–19. Rabbi Yoḥanan; anyone the model marks as deriving it is he. Just as there the Torah punishes only after warning, so here; the flags mark a warning and a punishment, and a punishment requires a warning. -/
namespace Talmud.RabbiYochananDerivesBringingFromBringing
open Catalog

def paragraph18 : List String := ["אלא", "כדרבי", "יוחנן", "דאמר", "אתיא", "הבאה", "הבאה"]
def paragraph19 : List String := ["מה", "להלן", "לא", "ענש", "אא\"כ", "הזהיר", "אף", "כאן", "לא", "ענש", "אא\"כ", "הזהיר"]

def words : List String := paragraph18 ++ paragraph19
abbrev punishes (warned punish : Bool) : Bool := !punish || warned
abbrev derivedBy (p : Person) : Bool := decide (p = «rabbi-yochanan-b-napacha»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["כדרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 2 = ["כדרבי", "יוחנן"]) ∧
    (∀ p : Person, derivedBy p = true → p = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (p w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["מה", "להלן", "לא", "ענש"]) ∧
    (punishes false true = false ∧ punishes true p = true ∧ punishes w false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

end Talmud.RabbiYochananDerivesBringingFromBringing
