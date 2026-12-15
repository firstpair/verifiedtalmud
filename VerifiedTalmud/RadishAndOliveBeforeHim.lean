import VerifiedTalmud.Catalog
/-! 41a:5. The flags mark that the radish is the main food and that an olive is also before him. Only when the radish is main does its blessing exempt the olive; otherwise he blesses each. The flags mark that the olive is of the seven species and that the ruling follows Rabbi Yehuda. Of two foods with the same blessing he chooses the olive; the Sages let him choose either. -/
namespace Talmud.RadishAndOliveBeforeHim
open Catalog

def words : List String := ["לעולם", "בצנון", "עיקר", "עסקינן", "וכי", "פליגי", "רבי", "יהודה", "ורבנן", "במילתא", "אחריתי", "פליגי", "וחסורי", "מחסרא", "והכי", "קתני", "היו", "לפניו", "צנון", "וזית", "מברך", "על", "הצנון", "ופוטר", "את", "הזית", "בד\"א", "כשהצנון", "עיקר", "אבל", "אין", "הצנון", "עיקר", "ד\"ה", "מברך", "על", "זה", "וחוזר", "ומברך", "על", "זה", "ושני", "מינין", "בעלמא", "שברכותיהן", "שוות", "מברך", "על", "איזה", "מהן", "שירצה", "רבי", "יהודה", "אומר", "מברך", "על", "הזית", "שהזית", "ממין", "שבעה"]

abbrev radishExempts (radishMain olivePresent : Bool) : Bool := radishMain && olivePresent
abbrev yehudaPicksOlive (sevenSpecies yehudaView : Bool) : Bool := sevenSpecies && yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (r o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 6 = ["מברך", "על", "הצנון", "ופוטר", "את", "הזית"]) ∧
    (radishExempts r o = true ↔ r = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

theorem consequence (s y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 54).take 6 = ["מברך", "על", "הזית", "שהזית", "ממין", "שבעה"]) ∧
    (yehudaPicksOlive s y = true ↔ s = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases y <;> decide

end Talmud.RadishAndOliveBeforeHim
