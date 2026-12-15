import VerifiedTalmud.Catalog
/-! 26b:15–16. The first flag marks placing fire on the altar, the second flaying or cutting. Flaying and cutting are equal for every offering and need no priest. The verse mentions priests at placing fire, so only that requires priesthood, not the flaying and cutting before it. -/
namespace Talmud.FlayingAndCuttingByANonPriest
open Catalog

def paragraph15 : List String := ["גמ׳", "תנא", "הפשיטן", "וניתוחן", "שוין", "בזר"]
def paragraph16 : List String := ["אמר", "חזקיה", "מניין", "להפשט", "וניתוח", "ששוה", "בזר", "שנאמר", "(ויקרא", "א,", "ז)", "ונתנו", "בני", "אהרן", "הכהן", "אש", "על", "המזבח", "נתינת", "אש", "בעיא", "כהונה", "הפשט", "וניתוח", "לא", "בעיא", "כהונה"]

def words : List String := paragraph15 ++ paragraph16
abbrev needsPriest (placingFire flayingOrCutting : Bool) : Bool := placingFire && !flayingOrCutting

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 7).take 1 = ["חזקיה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 2).take 4 = ["הפשיטן", "וניתוחן", "שוין", "בזר"]) ∧
    (needsPriest p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 24).take 9 = ["נתינת", "אש", "בעיא", "כהונה", "הפשט", "וניתוח", "לא", "בעיא", "כהונה"]) ∧
    (needsPriest true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FlayingAndCuttingByANonPriest
