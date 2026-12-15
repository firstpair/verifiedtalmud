import VerifiedTalmud.Catalog
/-! 25a:20–21. The first flag marks a partition put up on Shabbat, the second use for carrying. The baraita calls it a valid partition, whether put up unwittingly or intentionally. Only for throwing into it; carrying within it is forbidden. -/
namespace Talmud.PartitionMadeOnShabbatForThrowing
open Catalog

def paragraph20 : List String := ["ותניא", "כל", "מחיצה", "הנעשה", "בשבת", "בין", "בשוגג", "בין", "במזיד", "שמה", "מחיצה"]
def paragraph21 : List String := ["לאו", "איתמר", "עלה", "אמר", "רב", "נחמן", "לא", "שנו", "אלא", "לזרוק", "אבל", "לטלטל", "אסור"]

def words : List String := paragraph20 ++ paragraph21
abbrev validFor (madeOnShabbat forCarrying : Bool) : Bool := !madeOnShabbat || !forCarrying

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 1).take 10 = ["כל", "מחיצה", "הנעשה", "בשבת", "בין", "בשוגג", "בין", "במזיד", "שמה", "מחיצה"]) ∧
    (validFor true false = true ∧ validFor false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 7 = ["לא", "שנו", "אלא", "לזרוק", "אבל", "לטלטל", "אסור"]) ∧
    (validFor true true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.PartitionMadeOnShabbatForThrowing
