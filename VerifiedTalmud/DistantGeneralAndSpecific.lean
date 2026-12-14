import VerifiedTalmud.Catalog
/-! 55b:9–10. The first flag records that the general and specific are adjacent; the second takes Rabbi Aptoriki’s view, which has no catalog entry. The baraita derives the place of slaughter of the sin offering from distant verses, as if distance did not prevent the inference. Rav Adda bar Ahava is not named, since the catalog has two of that name. -/
namespace Talmud.DistantGeneralAndSpecific
open Catalog

def paragraph9 : List String := ["אמר", "רבי", "אפטוריקי", "משום", "דהוי", "כלל", "ופרט", "המרוחקין", "זה", "מזה", "וכל", "כלל", "ופרט", "המרוחקין", "זה", "מזה", "אין", "דנין", "אותן", "בכלל", "ופרט"]
def paragraph10 : List String := ["מתיב", "רב", "אדא", "בר", "אהבה", "ואמרי", "לה", "כדי", "וכלל", "ופרט", "המרוחקין", "זה", "מזה", "אין", "דנין", "אותן", "בכלל", "ופרט", "והתניא", "(ויקרא", "ד,", "כד)", "ושחט", "אותו", "במקום", "אשר", "ישחט", "העולה", "לפני", "ה'", "חטאת", "הוא", "היכן", "עולה", "נשחטת", "בצפון", "אף", "זה", "בצפון"]

def words : List String := paragraph9 ++ paragraph10
abbrev klalUfrat (adjacent aptorikiView : Bool) := adjacent || !aptorikiView

theorem textualCase (a : Bool) :
    ((words.drop 11).take 8 = ["כלל", "ופרט", "המרוחקין", "זה", "מזה", "אין", "דנין", "אותן"]) ∧
    (klalUfrat false true = false ∧ klalUfrat true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    ((words.drop 53).take 7 = ["היכן", "עולה", "נשחטת", "בצפון", "אף", "זה", "בצפון"]) ∧
    (klalUfrat d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DistantGeneralAndSpecific
