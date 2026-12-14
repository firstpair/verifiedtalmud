import VerifiedTalmud.Catalog
/-! 52b:15–17. Rav Naḥman in the name of Rabba bar Avuh: “love your neighbour” requires the gentlest death. The first flag marks that the killer of a slave dies by the sword, the second that strangulation is the lighter death; the argument holds only on that view. -/
namespace Talmud.BeautifulDeathAndTheSword
open Catalog

def paragraph15 : List String := ["ואימא", "דעביד", "ליה", "גיסטרא", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "קרא", "(ויקרא", "יט,", "יח)", "ואהבת", "לרעך", "כמוך", "ברור", "לו", "מיתה", "יפה"]
def paragraph16 : List String := ["אשכחן", "דקטל", "עבדא", "בר", "חורין", "מנא", "לן"]
def paragraph17 : List String := ["ולאו", "קל", "וחומר", "הוא", "קטל", "עבדא", "בסייף", "בר", "חורין", "בחנק"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev chosenMethod (cutInHalf decapitate : Bool) := decapitate && !cutInHalf
abbrev freemanBySword (slaveBySword strangulationLighter : Bool) := slaveBySword && strangulationLighter

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 7).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 19).take 4 = ["ברור", "לו", "מיתה", "יפה"]) ∧
    (chosenMethod false true = true ∧ chosenMethod true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 34).take 6 = ["קטל", "עבדא", "בסייף", "בר", "חורין", "בחנק"]) ∧
    (freemanBySword true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BeautifulDeathAndTheSword
