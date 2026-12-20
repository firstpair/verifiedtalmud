import VerifiedTalmud.Catalog
/-! 60b:19. Rava treats the two terms as naming inseparable features. Track the baraita’s initial pairs of a term and an object. Adding neshekh for food leaves only the other term with money. The continuation assigns the additional money phrase to ribbit. For the person under discussion both terms now cover either class of goods, matching Rava’s two prohibitions. -/
namespace Talmud.TwoTermsForIncrease
open Catalog

def words : List String := ["ת\"ר", "(ויקרא", "כה,", "לז)", "את", "כספך", "לא", "תתן", "לו", "בנשך", "ובמרבית", "לא", "תתן", "אכלך", "אין", "לי", "אלא", "נשך", "בכסף", "וריבית", "באוכל", "נשך", "באוכל", "מנין", "ת\"ל", "(דברים", "כג,", "כ)", "נשך", "אוכל", "ריבית", "בכסף", "מנין", "תלמוד", "לומר", "נשך", "כסף"]
def context60bp18 : List String := ["אלא", "אמר", "רבא", "אי", "אתה", "מוצא", "לא", "נשך", "בלא", "תרבית", "ולא", "תרבית", "בלא", "נשך", "ולא", "חלקן", "הכתוב", "אלא", "לעבור", "עליו", "בשני", "לאוין"]
def context61ap1 : List String := ["אם", "אינו", "ענין", "לנשך", "כסף", "שהרי", "כבר", "נאמר", "(דברים", "כג,", "כ)", "לא", "תשיך", "לאחיך", "תנהו", "ענין", "לרבית", "כסף"]


def explicitPair (money neshekh : Bool) := money == neshekh
def withFood (money neshekh : Bool) := explicitPair money neshekh || (!money && neshekh)
def bothTerms (money neshekh : Bool) := withFood money neshekh || (money && !neshekh)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context60bp18.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem firstExtension (money neshekh : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 7 = ["אין", "לי", "אלא", "נשך", "בכסף", "וריבית", "באוכל"] ∧
     (words.drop 21).take 9 = ["נשך", "באוכל", "מנין", "ת\"ל", "(דברים", "כג,", "כ)", "נשך", "אוכל"]) ∧
    (withFood money neshekh = false ↔ money = true ∧ neshekh = false) := by
  refine ⟨by decide, ?_⟩
  cases money <;> cases neshekh <;> decide

theorem twoProhibitions (money : Bool) :
    (inPassage «rava» = true ∧
     (context60bp18.drop 18).take 4 = ["לעבור", "עליו", "בשני", "לאוין"] ∧
     (context61ap1.drop 14).take 4 = ["תנהו", "ענין", "לרבית", "כסף"] ∧
     (words.drop 30).take 7 = ["ריבית", "בכסף", "מנין", "תלמוד", "לומר", "נשך", "כסף"]) ∧
    (bothTerms money true = true ∧ bothTerms money false = true ∧ explicitPair money true ≠ explicitPair money false) := by
  refine ⟨by decide, ?_⟩
  cases money <;> decide

end Talmud.TwoTermsForIncrease
