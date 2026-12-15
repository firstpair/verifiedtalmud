import VerifiedTalmud.Catalog
/-! 101a:1–3. The first flag marks that the animal’s meat is permitted, the second that its sciatic nerve is forbidden. For a non-kosher animal the meat is forbidden, so he exempts. Rabbi Shimon of the Mishnah is Rabbi Shimon bar Yoḥai. Rava reads the verse as applying the prohibition only to an animal whose nerve is forbidden and whose meat is permitted; a kosher animal qualifies once its nerve is forbidden. -/
namespace Talmud.SciaticNerveOfAForbiddenAnimal
open Catalog

def paragraph1 : List String := ["ורבי", "שמעון", "פוטר"]
def paragraph2 : List String := ["ור\"ש", "מה", "נפשך", "אי", "איסור", "חל", "על", "איסור", "ליחייב", "נמי", "משום", "גיד", "אי", "אין", "איסור", "חל", "על", "איסור", "ליחייב", "משום", "טומאה", "דקדים", "ואי", "אין", "בגידין", "בנותן", "טעם", "ליחייב", "משום", "גיד"]
def paragraph3 : List String := ["אמר", "רבא", "לעולם", "קסבר", "אין", "בגידים", "בנותן", "טעם", "ושאני", "התם", "דאמר", "קרא", "(בראשית", "לב,", "לג)", "על", "כן", "לא", "יאכלו", "בני", "ישראל", "את", "גיד", "הנשה", "מי", "שגידו", "אסור", "ובשרו", "מותר", "יצתה", "זו", "שגידו", "אסור", "ובשרו", "אסור"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev nerveLiable (meatPermitted nerveForbidden : Bool) : Bool := meatPermitted && nerveForbidden

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["ורבי", "שמעון"]) else
  if p = «rava» then decide ((words.drop 33).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["ורבי", "שמעון", "פוטר"]) ∧
    (nerveLiable false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 57).take 5 = ["מי", "שגידו", "אסור", "ובשרו", "מותר"]) ∧
    (nerveLiable true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SciaticNerveOfAForbiddenAnimal
