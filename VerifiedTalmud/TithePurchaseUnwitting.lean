import VerifiedTalmud.Catalog
/-! 56a:1. The first flag marks an unwitting purchase, the second a purchase intended to take the money out of its sanctity. An intentional purchase for a peace offering stands. Where the intent was to desacralize the money, the money returns whether the act was unwitting or intentional. -/
namespace Talmud.TithePurchaseUnwitting
open Catalog

def words : List String := ["ואם", "לקח", "בשוגג", "יחזרו", "דמים", "למקומם", "במזיד", "תעלה", "ותאכל", "במקום", "אמר", "רבי", "יהודה", "במה", "דברים", "אמורים", "במתכוין", "ולקח", "תחילה", "לשם", "שלמים", "אבל", "במתכוין", "להוציא", "מעות", "מעשר", "שני", "לחולין", "בין", "שוגג", "בין", "מזיד", "יחזרו", "דמים", "למקומם"]

abbrev moneyReturns (unwitting intentToDesacralize : Bool) := unwitting || intentToDesacralize

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 4 = ["אמר", "רבי", "יהודה", "במה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["ואם", "לקח", "בשוגג", "יחזרו", "דמים", "למקומם"]) ∧
    (moneyReturns true i = true ∧ moneyReturns false false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 7 = ["בין", "שוגג", "בין", "מזיד", "יחזרו", "דמים", "למקומם"]) ∧
    (moneyReturns u true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TithePurchaseUnwitting
