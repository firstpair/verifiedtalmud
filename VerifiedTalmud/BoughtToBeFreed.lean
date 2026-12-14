import VerifiedTalmud.Catalog
/-! 63a:1. A true flag means the purchase took place. The document makes the release take effect from the time of writing once that happens. Rabbi reads the verse as speaking of this case. -/
namespace Talmud.BoughtToBeFreed
open Catalog

def words : List String := ["(דברים", "כג,", "טז)", "לא", "תסגיר", "עבד", "אל", "אדוניו", "רבי", "אומר", "בלוקח", "עבד", "על", "מנת", "לשחררו", "הכתוב", "מדבר", "היכי", "דמי", "אמר", "רב", "נחמן", "בר", "יצחק", "כגון", "דכתב", "ליה", "לכשאקחך", "הרי", "עצמך", "קנוי", "לך", "מעכשיו"]

abbrev selfOwned (bought : Bool) := bought

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 8).take 2 = ["רבי", "אומר"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 21).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 27).take 6 = ["לכשאקחך", "הרי", "עצמך", "קנוי", "לך", "מעכשיו"]) ∧
    (selfOwned b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 10).take 5 = ["בלוקח", "עבד", "על", "מנת", "לשחררו"]) ∧
    (selfOwned false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.BoughtToBeFreed
