import VerifiedTalmud.Catalog
/-! 12a:16. The mother alleges a value of one peruta on the earlier day. The second flag concerns evidentiary sufficiency. The aligned reply identifies Rav Hisda. He rejects the power of this testimony alone to forbid her to the later man, leaving actual past value distinct. -/
namespace Talmud.TheMothersValuationOfTheStone
open Catalog

def words : List String := ["אמרה", "ליה", "אימיה", "והא", "ההוא", "יומא", "דקדשה", "הוה", "ביה", "שוה", "פרוטה", "אמר", "לה", "לאו", "כל", "כמינך", "דאסרת", "לה", "אבתרא"]

abbrev established671 (claimed sufficient : Bool) := claimed && sufficient

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 11).take 2 = ["אמר", "לה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 11 = ["אמרה", "ליה", "אימיה", "והא", "ההוא", "יומא", "דקדשה", "הוה", "ביה", "שוה", "פרוטה"]) ∧
    (established671 true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 11).take 8 = ["אמר", "לה", "לאו", "כל", "כמינך", "דאסרת", "לה", "אבתרא"]) ∧
    (established671 c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheMothersValuationOfTheStone
