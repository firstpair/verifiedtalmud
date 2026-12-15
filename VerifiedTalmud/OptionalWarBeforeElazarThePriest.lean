import VerifiedTalmud.Catalog
/-! 16a:16–17. The first flag marks the king, the second the Sanhedrin. Joshua was told to stand before Elazar the priest; the king alone may not go out. “He” is the king, “all the children of Israel with him” the priest anointed for war, and “all the congregation” the Sanhedrin: three parties. -/
namespace Talmud.OptionalWarBeforeElazarThePriest
open Catalog

def paragraph16 : List String := ["אין", "מוציאין", "כו':", "מנהני", "מילי", "אמר", "ר'", "אבהו", "דאמר", "קרא", "(במדבר", "כז,", "כא)", "ולפני", "אלעזר", "הכהן", "יעמוד"]
def paragraph17 : List String := ["הוא", "זה", "מלך", "וכל", "בני", "ישראל", "אתו", "זה", "משוח", "מלחמה", "וכל", "העדה", "זה", "סנהדרי"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayGoToWar (king sanhedrin : Bool) : Bool := king && sanhedrin
abbrev partiesNamed (king priest : Bool) (others : Nat) : Nat := (if king then 1 else 0) + (if priest then 1 else 0) + others

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 5).take 3 = ["אמר", "ר'", "אבהו"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 13).take 4 = ["ולפני", "אלעזר", "הכהן", "יעמוד"]) ∧
    (mayGoToWar true false = false ∧ mayGoToWar k true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 17).take 14 = ["הוא", "זה", "מלך", "וכל", "בני", "ישראל", "אתו", "זה", "משוח", "מלחמה", "וכל", "העדה", "זה", "סנהדרי"]) ∧
    (partiesNamed true true 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OptionalWarBeforeElazarThePriest
