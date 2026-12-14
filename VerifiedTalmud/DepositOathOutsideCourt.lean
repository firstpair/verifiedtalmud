import VerifiedTalmud.Catalog
/-! 31b:4. A true flag means the denial took place in court. Whether the oath was self-imposed or administered by others makes no difference to either view. The Sages impose liability for any denial. -/
namespace Talmud.DepositOathOutsideCourt
open Catalog

def words : List String := ["אמרו", "ליה", "רבנן", "לרב", "פפא", "מי", "מצית", "אמרת", "דלאו", "בדון", "מינה", "ומינה", "פליגי", "והתנן", "גבי", "פקדון", "שבועת", "הפקדון", "נוהגת", "באנשים", "ובנשים", "ברחוקין", "ובקרובין", "בכשרין", "ובפסולין", "בפני", "ב\"ד", "ושלא", "בפני", "ב\"ד", "מפי", "עצמו", "ומפי", "אחרים", "אינו", "חייב", "עד", "שיכפור", "בו", "בב\"ד", "דברי", "ר\"מ", "וחכ\"א", "בין", "מפי", "עצמו", "ובין", "מפי", "אחרים", "כיון", "שכפר", "בו", "חייב"]

abbrev firstView (court : Bool) := court
abbrev sagesView (_court : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 2 = ["לרב", "פפא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 34).take 5 = ["אינו", "חייב", "עד", "שיכפור", "בו"]) ∧
    (firstView c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 43).take 10 = ["בין", "מפי", "עצמו", "ובין", "מפי", "אחרים", "כיון", "שכפר", "בו", "חייב"]) ∧
    (firstView c ≠ sagesView c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DepositOathOutsideCourt
