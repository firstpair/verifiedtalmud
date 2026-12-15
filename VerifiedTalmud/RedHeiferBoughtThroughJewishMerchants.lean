import VerifiedTalmud.Catalog
/-! 24a:4–5. The first flag says it came from a gentile, the second that Jewish merchants bought it first. It was bought through Jewish merchants, so the purchase stands. The first flag says the view is Rabbi Eliezer’s, the second that the animal was not watched. On Sheila’s account Rabbi Eliezer’s reason comes from a verse, not from a concern about bestiality. -/
namespace Talmud.RedHeiferBoughtThroughJewishMerchants
open Catalog

def paragraph4 : List String := ["התם", "על", "ידי", "תגרי", "ישראל", "זבון"]
def paragraph5 : List String := ["ורבי", "אליעזר", "לא", "חייש", "לרביעה"]

def words : List String := paragraph4 ++ paragraph5
abbrev purchaseOk (fromGentile viaJewishMerchants : Bool) : Bool := !fromGentile || viaJewishMerchants
abbrev concern (eliezer unwatched : Bool) : Bool := !eliezer && unwatched

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 6 = ["התם", "על", "ידי", "תגרי", "ישראל", "זבון"]) ∧
    (purchaseOk g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 5 = ["ורבי", "אליעזר", "לא", "חייש", "לרביעה"]) ∧
    (concern true u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.RedHeiferBoughtThroughJewishMerchants
