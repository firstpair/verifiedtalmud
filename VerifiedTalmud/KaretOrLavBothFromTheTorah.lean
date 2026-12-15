import VerifiedTalmud.Catalog
/-! 119a:12. The flags mark each prohibition as karet and that both are by Torah law. When both are from the Torah, their severity makes no difference to the concern. Rava both rejects it and then gives his own reason. -/
namespace Talmud.KaretOrLavBothFromTheTorah
open Catalog

def words : List String := ["אמר", "רבא", "מכדי", "הא", "דאורייתא", "והא", "דאורייתא", "מה", "לי", "איסור", "כרת", "מה", "לי", "איסור", "לאו", "אלא", "אמר", "רבא"]

abbrev differs (karetA karetB : Bool) (bothTorah : Bool) : Bool := !bothTorah && (karetA != karetB)
abbrev objector : Person := «rava»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 8 = ["מה", "לי", "איסור", "כרת", "מה", "לי", "איסור", "לאו"]) ∧
    (differs a b true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 15).take 3 = ["אלא", "אמר", "רבא"]) ∧
    (objector = «rava» ∧ differs true false true = false ∧ differs true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KaretOrLavBothFromTheTorah
