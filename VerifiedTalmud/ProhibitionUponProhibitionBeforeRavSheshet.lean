import VerifiedTalmud.Catalog
/-! 77b:9–10. Rabbi Shimon says he is exempt, since a prohibition does not take effect on a prohibition; the Rabbis hold it does. The flag selects Rabbi Shimon’s view. Rav Sheshet, before whom the tanna taught it; anyone the model marks as so attributing is he. Rabbi Shimon is Rabbi Shimon bar Yoḥai. -/
namespace Talmud.ProhibitionUponProhibitionBeforeRavSheshet
open Catalog

def paragraph9 : List String := ["תני", "תנא", "קמיה", "דרב", "ששת", "כל", "שהוא", "(ויקרא", "כא,", "יד)", "ביקח", "הרי", "הוא", "(ויקרא", "כא,", "יד)", "בלא", "יקח", "כל", "שאינו", "ביקח", "אינו", "בלא", "יקח", "פרט", "לכהן", "גדול", "שבא", "על", "אחותו", "אלמנה"]
def paragraph10 : List String := ["אמר", "ליה", "דאמר", "לך", "מני", "ר'", "שמעון", "היא", "דאמר", "אין", "איסור", "חל", "על", "איסור", "דתניא", "רבי", "שמעון", "אומר", "האוכל", "נבילה", "ביום", "הכפורים", "פטור", "דאי", "רבנן", "הא", "אמרי", "איסור", "חל", "על", "איסור"]

def words : List String := paragraph9 ++ paragraph10
abbrev liableYomKippur (shimonView : Bool) : Bool := !shimonView
abbrev attributes (p : Person) : Bool := decide (p = «rav-sheshet»)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 3 = ["קמיה", "דרב", "ששת"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 45).take 4 = ["דתניא", "רבי", "שמעון", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 49).take 5 = ["האוכל", "נבילה", "ביום", "הכפורים", "פטור"]) ∧
    (liableYomKippur true = false ∧ liableYomKippur false = true ∧ liableYomKippur s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["תני", "תנא", "קמיה", "דרב", "ששת"]) ∧
    (∀ p : Person, attributes p = true → p = «rav-sheshet») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.ProhibitionUponProhibitionBeforeRavSheshet
