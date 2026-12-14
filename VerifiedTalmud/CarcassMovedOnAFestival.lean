import VerifiedTalmud.Catalog
/-! 27b:4–5. The flags mark an animal already dead before the Festival and the view of Rabbi Shimon, who allows cutting a carcass for dogs. The unattributed mishna, as Rabbi Tarfon was told, forbids moving one that died on the Festival. Rabbi Yehuda forbids a carcass that was not one before Shabbat; one that died beforehand was ready for the dogs and may be moved on any view. Rabbi Shimon is taken as bar Yoḥai and Rabbi Yehuda as bar Ilai, the tannaim of the mishna. -/
namespace Talmud.CarcassMovedOnAFestival
open Catalog

def paragraph4 : List String := ["מתני׳", "בהמה", "שמתה", "לא", "יזיזנה", "ממקומה", "ומעשה", "ושאלו", "את", "רבי", "טרפון", "עליה", "ועל", "החלה", "שנטמאת", "ונכנס", "לבית", "המדרש", "ושאל", "ואמרו", "לו", "לא", "יזיזם", "ממקומם:"]
def paragraph5 : List String := ["גמ׳", "לימא", "תנן", "סתמא", "דלא", "כר'", "שמעון", "(דתנן)", "ר'", "שמעון", "אומר", "מחתכין", "את", "הדלועין", "לפני", "הבהמה", "ואת", "הנבלה", "לפני", "הכלבים", "ר'", "יהודה", "אומר", "אם", "לא", "היתה", "נבלה", "מערב", "שבת", "אסורה"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayMoveCarcass (diedBefore followsShimon : Bool) : Bool := followsShimon || diedBefore

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 9).take 2 = ["רבי", "טרפון"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 33).take 2 = ["שמעון", "אומר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 45).take 2 = ["יהודה", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 3 = ["לא", "יזיזנה", "ממקומה"]) ∧
    (mayMoveCarcass false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 47).take 7 = ["אם", "לא", "היתה", "נבלה", "מערב", "שבת", "אסורה"]) ∧
    (mayMoveCarcass true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CarcassMovedOnAFestival
