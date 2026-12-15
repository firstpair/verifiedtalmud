import VerifiedTalmud.Catalog
/-! 26a:1–2. The flags mark Rabbi Shimon’s view, a blemish seen before the Festival, and a permanent blemish. For the first tanna a permanent blemish suffices. The flags are as before. For Rabbi Shimon a blemish not seen before the Festival leaves the animal unprepared. -/
namespace Talmud.FirstbornInACisternOnTheFestival
open Catalog

def paragraph1 : List String := ["אם", "יש", "בו", "מום", "יעלה", "וישחוט", "ואם", "לאו", "לא", "ישחוט", "ר'", "שמעון", "אומר", "כל", "שאין", "מומו", "ניכר", "מבעוד", "יום", "אין", "זה", "מן", "המוכן:"]
def paragraph2 : List String := ["גמ׳", "במאי", "קא", "מפלגי", "אי", "נימא", "ברואין", "מומין", "קמפלגי", "דר'", "יהודה", "סבר", "רואין", "מומין", "בי\"ט", "ור'", "שמעון", "סבר", "אין", "רואין", "מומין", "בי\"ט", "ולפלגו", "ברואין", "מומין", "דעלמא"]

def words : List String := paragraph1 ++ paragraph2
abbrev maySlaughter (shimon blemishSeenBeforeFestival permanent : Bool) : Bool := permanent && (!shimon || blemishSeenBeforeFestival)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 2 = ["ר'", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 32).take 2 = ["דר'", "יהודה"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["אם", "יש", "בו", "מום", "יעלה", "וישחוט"]) ∧
    (maySlaughter false s p = p) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 9 = ["כל", "שאין", "מומו", "ניכר", "מבעוד", "יום", "אין", "זה", "מן"]) ∧
    (maySlaughter true false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FirstbornInACisternOnTheFestival
