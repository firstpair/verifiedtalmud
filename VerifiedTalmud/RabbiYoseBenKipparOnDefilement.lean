import VerifiedTalmud.Catalog
/-! 11b:11. On his view the word is written about one who remarries his divorcée, not about a sota; the flags mark the remarried divorcée and the sota. Rabbi Yosei ben Keifar, the Tanna; anyone the model marks as holding this view is he. -/
namespace Talmud.RabbiYoseBenKipparOnDefilement
open Catalog

def words : List String := ["כי", "תיבעי", "לך", "אליבא", "דרבי", "יוסי", "בן", "כיפר", "מאי", "אע\"ג", "דאמר", "ר'", "יוסי", "בן", "כיפר", "טומאה", "במחזיר", "גרושתו", "הוא", "דכתיבא", "מיעט", "רחמנא", "היא", "תועבה", "ואין", "צרתה", "תועבה", "או", "דלמא", "היא", "תועבה", "ואין", "בניה", "תועבין", "הא", "צרתה", "תועבה"]

abbrev defilementOf (remarriedDivorcee _sota : Bool) : Bool := remarriedDivorcee
abbrev heldThis (p : Person) : Bool := decide (p = «rabbi-yose-b-kippar»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-kippar» then decide ((words.drop 5).take 3 = ["יוסי", "בן", "כיפר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-kippar» = true ∧
     (words.drop 15).take 5 = ["טומאה", "במחזיר", "גרושתו", "הוא", "דכתיבא"]) ∧
    (defilementOf true s = true ∧ defilementOf false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-kippar» = true ∧
     (words.drop 5).take 3 = ["יוסי", "בן", "כיפר"]) ∧
    (∀ p : Person, heldThis p = true → p = «rabbi-yose-b-kippar») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RabbiYoseBenKipparOnDefilement
