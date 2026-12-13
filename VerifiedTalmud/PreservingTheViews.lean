import VerifiedTalmud.Catalog
/-! 24a:4. Abaye and Rava on whether the positions must be reversed. -/
namespace Talmud.PreservingTheViews
open Catalog

def words : List String := ["אמר", "אביי", "איפוך", "רבא", "אמר", "לעולם", "לא", "תיפוך", "והכא", "במעשר", "דאתא", "מבי", "נשא", "עסקינן", "ור\"מ", "לטעמיה", "דאמר", "מעשר", "ממון", "הקדש", "הוא", "ולא", "קני", "ליה", "בעל"]

def change (p : Person) := if p = «abaye» then (words.drop 2).take 1 else if p = «rava» then (words.drop 6).take 2 else []
def basis (a b : Person) := if (a,b) = («rava»,«rabbi-meir») then words.drop 17 else []
theorem alternative : change «abaye» = ["איפוך"] ∧ change «rava» = ["לא","תיפוך"] ∧
    (basis «rava» «rabbi-meir»).take 4 = ["מעשר","ממון","הקדש","הוא"] := by decide
theorem ground : (basis «rava» «rabbi-meir»).drop 4 = ["ולא","קני","ליה","בעל"] ∧
    (words.drop 9).take 4 = ["במעשר","דאתא","מבי","נשא"] := by decide

end Talmud.PreservingTheViews
