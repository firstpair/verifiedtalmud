import VerifiedTalmud.Catalog
/-! 106b:14–15. The first flag marks that the land did its owner’s mission, the second that the produce spoiled. The orchard yielded properly and the wine soured later, so the tenant pays good wine. The one who compared, Rav Kahana, is left unnamed. Grapes that shrank and sheaves that were blighted mean the land itself failed. -/
namespace Talmud.LandThatDidItsMission
open Catalog

def paragraph14 : List String := ["ההוא", "גברא", "דקבל", "פרדס", "מחבריה", "בעשר", "דני", "חמרא", "תקיף", "ההוא", "חמרא", "סבר", "רב", "כהנא", "למימר", "היינו", "מתני'", "לקתה", "נותן", "לו", "מתוכה", "אמר", "ליה", "רב", "אשי", "מי", "דמי", "התם", "לא", "עבדא", "ארעא", "שליחותא", "הכא", "עבדא", "ארעא", "שליחותא"]
def paragraph15 : List String := ["ומודה", "רב", "אשי", "בעינבי", "דכדום", "ובשדה", "שלקתה", "בעומריה:"]

def words : List String := paragraph14 ++ paragraph15
abbrev payFromYield (landDidMission produceSpoiled : Bool) : Bool := !landDidMission && produceSpoiled

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 36).take 3 = ["ומודה", "רב", "אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 25).take 7 = ["מי", "דמי", "התם", "לא", "עבדא", "ארעא", "שליחותא"]) ∧
    (payFromYield true s = false ∧ payFromYield false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 36).take 5 = ["ומודה", "רב", "אשי", "בעינבי", "דכדום"]) ∧
    (payFromYield l true = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LandThatDidItsMission
