import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 70b:7–8. The flags mark a fear that the High Priest weakens and a fear that he is negligent. Rabbi Yehuda (bar Il’ai) fears weakness, so the service of the day comes early. Once he has begun, he offers six of the seven lambs, lest he be negligent later; Rabbi Yehuda offers one first and the other six after the service. The flag marks Rabbi Yehuda’s view. -/
namespace Talmud.OneLambOrSixBeforeTheService
open Catalog

def paragraph7 : List String := ["במאי", "קא", "מיפלגי", "ר'", "יהודה", "סבר", "עביד", "חד", "כדכתיב", "מלבד", "עולת", "הבקר", "והדר", "עביד", "עבודת", "היום", "דילמא", "חולשא", "חליש", "כהן", "גדול"]
def paragraph8 : List String := ["ור'", "אלעזר", "בר'", "שמעון", "סבר", "כיון", "דאתחיל", "עביד", "ששה", "דילמא", "פשע", "דלגבי", "עבודת", "היום", "זריז", "הוא"]

def words : List String := paragraph7 ++ paragraph8
abbrev serviceOfDayEarly (fearWeakness fearNegligence : Bool) := fearWeakness && !fearNegligence
abbrev offeredFirst (yehudaView : Bool) : Nat := if yehudaView then 1 else 6

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 3 = ["ר'", "יהודה", "סבר"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 21).take 5 = ["ור'", "אלעזר", "בר'", "שמעון", "סבר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((paragraph8.drop 2).take 2 = ["בר'", "שמעון"]) else
  false

theorem textualCase (w : Bool) :
    (participant «shimon-bar-yochai» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 16).take 5 = ["דילמא", "חולשא", "חליש", "כהן", "גדול"]) ∧
    (serviceOfDayEarly true false = true ∧ serviceOfDayEarly w true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (y : Bool) :
    (participant «shimon-bar-yochai» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 30).take 7 = ["דילמא", "פשע", "דלגבי", "עבודת", "היום", "זריז", "הוא"]) ∧
    (offeredFirst y + (if y then 5 else 0) = 6)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.OneLambOrSixBeforeTheService
