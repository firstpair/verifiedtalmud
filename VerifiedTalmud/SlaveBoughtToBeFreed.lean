import VerifiedTalmud.Catalog
/-! 93b:3. Rabbi (Yehuda HaNasi) says the verse speaks of one who buys a slave in order to free him; without that purchase it does not apply. The flags mark that purpose and a written deed. The buyer wrote to the slave: when I buy you, you are acquired to yourself from now; with that deed the purpose to free him is effective. -/
namespace Talmud.SlaveBoughtToBeFreed
open Catalog

def words : List String := ["רבי", "דתניא", "(דברים", "כג,", "טז)", "לא", "תסגיר", "עבד", "אל", "אדוניו", "ר'", "אומר", "בלוקח", "עבד", "על", "מנת", "לשחררו", "הכתוב", "מדבר", "היכי", "דמי", "א\"ר", "נחמן", "בר", "יצחק", "דכתב", "ליה", "לכשאקחך", "הרי", "עצמך", "קנוי", "לך", "מעכשיו"]

abbrev verseApplies (boughtToFree wroteDeed : Bool) : Bool := boughtToFree && wroteDeed

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["רבי", "דתניא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 22).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 12).take 5 = ["בלוקח", "עבד", "על", "מנת", "לשחררו"]) ∧
    (verseApplies false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 27).take 6 = ["לכשאקחך", "הרי", "עצמך", "קנוי", "לך", "מעכשיו"]) ∧
    (verseApplies b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SlaveBoughtToBeFreed
