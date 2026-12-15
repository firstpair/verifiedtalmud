import VerifiedTalmud.Catalog
/-! 117b:13–14. The first flag marks Rabbi Meir’s view, the second that the two wives contradict each other on how he died. When one says he died and the other that he did not, the one who says he died marries and collects her ketubba. Rabbi Meir forbids both, since they contradict each other; Rabbi Yehuda and Rabbi Shimon permit both, since both agree he is not alive. Plain Rabbi Shimon of the Mishna is Rabbi Shimon bar Yoḥai. -/
namespace Talmud.DiedOrKilledSaidTheWives
open Catalog

def paragraph13 : List String := ["מתני׳", "אחת", "אומרת", "מת", "ואחת", "אומרת", "לא", "מת", "זו", "שאומרת", "מת", "תנשא", "ותטול", "כתובתה", "וזו", "שאומרת", "לא", "מת", "לא", "תנשא", "ולא", "תטול", "כתובתה"]
def paragraph14 : List String := ["אחת", "אומרת", "מת", "ואחת", "אומרת", "נהרג", "ר\"מ", "אומר", "הואיל", "ומכחישות", "זו", "את", "זו", "הרי", "אלו", "לא", "ינשאו", "ר'", "יהודה", "ור'", "שמעון", "אומרים", "הואיל", "וזו", "וזו", "מודות", "שאין", "קיים", "ינשאו", "עד", "אומר", "מת", "ועד", "אומר", "לא", "מת"]

def words : List String := paragraph13 ++ paragraph14
abbrev mayMarry (meirView contradictory : Bool) : Bool := !(meirView && contradictory)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 40).take 2 = ["ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 42).take 2 = ["ור'", "שמעון"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 6 = ["זו", "שאומרת", "מת", "תנשא", "ותטול", "כתובתה"]) ∧
    (mayMarry m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 45).take 7 = ["הואיל", "וזו", "וזו", "מודות", "שאין", "קיים", "ינשאו"]) ∧
    (mayMarry true true = false ∧ mayMarry false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DiedOrKilledSaidTheWives
