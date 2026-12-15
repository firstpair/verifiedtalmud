import VerifiedTalmud.Catalog
/-! 148b:17. The first flag marks one of the four terms, the second the word “inherit”; Rav Sheshet counts the four terms as language of gift. It adds “shall inherit” for one fit to inherit; the second flag marks that word, which suffices on its own. -/
namespace Talmud.FourTermsOfGift
open Catalog

def words : List String := ["אמר", "רב", "ששת", "יטול", "ויזכה", "ויחזיק", "ויקנה", "כולן", "לשון", "מתנה", "הן", "במתניתא", "תנא", "אף", "יחסין", "וירת", "בראוי", "ליורשו", "ור'", "יוחנן", "בן", "ברוקא", "היא"]

abbrev isGiftLanguage (oneOfFour inheritWord : Bool) : Bool := oneOfFour || inheritWord

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 1 = ["ששת"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 21).take 1 = ["ברוקא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 3).take 8 = ["יטול", "ויזכה", "ויחזיק", "ויקנה", "כולן", "לשון", "מתנה", "הן"]) ∧
    (isGiftLanguage true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 13).take 3 = ["אף", "יחסין", "וירת"]) ∧
    (isGiftLanguage f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FourTermsOfGift
