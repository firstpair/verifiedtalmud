import VerifiedTalmud.Catalog
/-! 69a:7. The flags record an unwitting act regarding Shabbat or the labors, Monbaz’s view, and one who knew the labor was forbidden but not that it brings an offering. Unwitting in either respect is the unwitting act of the Torah. The baraita follows Monbaz, for whom unawareness of the offering alone counts as unwitting. -/
namespace Talmud.UnwittingOfTheOfferingItself
open Catalog

def words : List String := ["מאן", "תנא", "להא", "דתנו", "רבנן", "שגג", "בזה", "ובזה", "זהו", "שוגג", "האמור", "בתורה", "הזיד", "בזה", "ובזה", "זו", "היא", "מזיד", "האמור", "בתורה", "שגג", "בשבת", "והזיד", "במלאכות", "או", "ששגג", "במלאכות", "והזיד", "בשבת", "או", "שאמר", "יודע", "אני", "שמלאכה", "זו", "אסורה", "אבל", "איני", "יודע", "שחייבין", "עליה", "קרבן", "או", "לא", "חייב", "כמאן", "כמונבז"]

abbrev offering (unwittingAny monobazView knowsOnlyProhibition : Bool) := unwittingAny || (monobazView && knowsOnlyProhibition)

def inPassage (p : Person) : Bool :=
  if p = «munbaz» then decide ((words.drop 46).take 1 = ["כמונבז"]) else
  false

theorem textualCase  :
    (inPassage «munbaz» = true ∧
     (words.drop 5).take 7 = ["שגג", "בזה", "ובזה", "זהו", "שוגג", "האמור", "בתורה"]) ∧
    (offering true false false = true ∧ offering false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «munbaz» = true ∧
     (words.drop 31).take 5 = ["יודע", "אני", "שמלאכה", "זו", "אסורה"]) ∧
    (offering false true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.UnwittingOfTheOfferingItself
