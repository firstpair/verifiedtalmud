import VerifiedTalmud.Catalog
/-! 173b:11. A true flag means the man stood surety for a stranger. Rabbi Yitzḥak offers the verse as the source for a guarantor’s obligation. -/
namespace Talmud.GarmentForStrangerSurety
open Catalog

def words : List String := ["אלא", "אמר", "רבי", "יצחק", "מהכא", "(משלי", "כ,", "טז)", "לקח", "בגדו", "כי", "ערב", "זר", "ובעד", "נכריה", "חבלהו"]

abbrev seized (surety : Bool) := surety

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 3 = ["אמר", "רבי", "יצחק"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 8).take 5 = ["לקח", "בגדו", "כי", "ערב", "זר"]) ∧
    (seized s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 5 = ["אלא", "אמר", "רבי", "יצחק", "מהכא"]) ∧
    (seized false = false ∧ seized s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GarmentForStrangerSurety
