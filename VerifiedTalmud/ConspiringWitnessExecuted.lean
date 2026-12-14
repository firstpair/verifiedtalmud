import VerifiedTalmud.Catalog
/-! 16b:3–5. Only once the accused has been put to death. He executed a witness while the accused lived, to remove that view. Witnesses are executed, flogged or made to pay only when both are refuted. Yehuda ben Tabbai then undertook to rule only before Shimon ben Shetaḥ. -/
namespace Talmud.ConspiringWitnessExecuted
open Catalog

def paragraph3 : List String := ["מאן", "תנא", "להא", "דתנו", "רבנן", "אמר", "רבי", "יהודה", "בן", "טבאי", "אראה", "בנחמה", "אם", "לא", "הרגתי", "עד", "זומם", "להוציא", "מלבן", "של", "צדוקין", "שהיו", "אומרים", "אין", "עדים", "זוממין", "נהרגין", "עד", "שיהרג", "הנידון"]
def paragraph4 : List String := ["אמר", "לו", "שמעון", "בן", "שטח", "אראה", "בנחמה", "אם", "לא", "שפכת", "דם", "נקי", "שהרי", "אמרו", "חכמים", "אין", "עדים", "זוממין", "נהרגין", "עד", "שיזומו", "שניהם", "ואין", "לוקין", "עד", "שיזומו", "שניהם", "ואין", "משלמין", "ממון", "עד", "שיזומו", "שניהם"]
def paragraph5 : List String := ["מיד", "קבל", "עליו", "יהודה", "בן", "טבאי", "שאינו", "מורה", "הלכה", "אלא", "בפני", "שמעון", "בן", "שטח"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev executed (sadduceeView accusedKilled : Bool) := if sadduceeView then accusedKilled else !accusedKilled
abbrev penalised (firstRefuted secondRefuted : Bool) := firstRefuted && secondRefuted

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-tabbai» then decide ((words.drop 6).take 4 = ["רבי", "יהודה", "בן", "טבאי"]) else
  if p = «shimon-b-shetach» then decide ((words.drop 32).take 3 = ["שמעון", "בן", "שטח"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «yehudah-b-tabbai» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     (words.drop 23).take 7 = ["אין", "עדים", "זוממין", "נהרגין", "עד", "שיהרג", "הנידון"]) ∧
    (executed true k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (s : Bool) :
    (inPassage «yehudah-b-tabbai» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     (words.drop 45).take 7 = ["אין", "עדים", "זוממין", "נהרגין", "עד", "שיזומו", "שניהם"]) ∧
    (penalised true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ConspiringWitnessExecuted
