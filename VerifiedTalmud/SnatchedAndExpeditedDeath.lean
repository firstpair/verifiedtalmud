import VerifiedTalmud.Catalog
/-! 28a:5. Days of illness are counted: none is a snatched death (0), one day is an expedited death (1). He calls it death at a stroke, from Ezekiel, whose wife died the same day; it applies to a death after at most one day. -/
namespace Talmud.SnatchedAndExpeditedDeath
open Catalog

def words : List String := ["ת\"ר", "מת", "פתאום", "זו", "היא", "מיתה", "חטופה", "חלה", "יום", "אחד", "ומת", "זו", "היא", "מיתה", "דחופה", "ר'", "חנניא", "בן", "גמליאל", "אומר", "זו", "היא", "מיתת", "מגפה", "שנאמר", "(יחזקאל", "כד,", "טז)", "בן", "אדם", "הנני", "לוקח", "ממך", "את", "מחמד", "עיניך", "במגפה", "וכתיב", "(יחזקאל", "כד,", "יח)", "ואדבר", "אל", "העם", "בבקר", "ותמת", "אשתי", "בערב"]

abbrev deathKind (daysSick : Nat) : Nat := if daysSick = 0 then 0 else if daysSick = 1 then 1 else 2
abbrev hananyaCalls (daysSick : Nat) : Bool := decide (daysSick ≤ 1)
abbrev sage : Person := «rabbi-hanina-b-gamliel»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 16).take 3 = ["חנניא", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 1).take 6 = ["מת", "פתאום", "זו", "היא", "מיתה", "חטופה"]) ∧
    (deathKind 0 = 0 ∧ deathKind 1 = 1 ∧ deathKind 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 41).take 7 = ["ואדבר", "אל", "העם", "בבקר", "ותמת", "אשתי", "בערב"]) ∧
    (sage = «rabbi-hanina-b-gamliel» ∧ hananyaCalls 1 = true ∧ hananyaCalls 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SnatchedAndExpeditedDeath
