import VerifiedTalmud.Catalog
/-! 23a:10–11. The first flag marks an item of the same kind as the offering, the second the bone of their dispute. Rabbi Yoḥanan ruled only about a bone, which is of the kind of the meat; oil is not of the kind of the handful, so his ruling does not settle it. The first flag marks an item that can be separated. Reish Lakish ruled only about a bone, which can be separated; squeezed oil cannot, so the dilemma stands for him as well and is left unresolved. -/
namespace Talmud.SqueezedOilAndTheBoneOfTheMeat
open Catalog

def paragraph10 : List String := ["תיבעי", "לר'", "יוחנן", "ותיבעי", "לריש", "לקיש", "תיבעי", "לר'", "יוחנן", "עד", "כאן", "לא", "קא", "אמר", "ר'", "יוחנן", "התם", "אלא", "בעצם", "דמינא", "דבשר", "הוא", "אבל", "האי", "דלאו", "דמינא", "דקומץ", "הוא", "לא"]
def paragraph11 : List String := ["או", "דלמא", "אפי'", "לריש", "לקיש", "לא", "קא", "אמר", "אלא", "בעצם", "דבר", "מפרש", "הוא", "ואי", "פריש", "לאו", "מצוה", "לאהדורי", "אבל", "שמן", "דלאו", "בר", "מפרש", "הוא", "לא", "או", "דלמא", "לא", "שנא", "תיקו:"]

def words : List String := paragraph10 ++ paragraph11
abbrev settledForYochanan (sameKind isBone : Bool) : Bool := sameKind && isBone
abbrev settledForLakish (separable isBone : Bool) : Bool := separable && isBone

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["לר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 2 = ["לריש", "לקיש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 13 = ["עד", "כאן", "לא", "קא", "אמר", "ר'", "יוחנן", "התם", "אלא", "בעצם", "דמינא", "דבשר", "הוא"]) ∧
    (settledForYochanan true true = true ∧ settledForYochanan false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 31).take 11 = ["אפי'", "לריש", "לקיש", "לא", "קא", "אמר", "אלא", "בעצם", "דבר", "מפרש", "הוא"]) ∧
    (settledForLakish true true = true ∧ settledForLakish false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SqueezedOilAndTheBoneOfTheMeat
