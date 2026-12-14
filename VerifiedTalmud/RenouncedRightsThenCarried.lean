import VerifiedTalmud.Catalog
/-! 69b:12. The first flag marks Rabbi Meir’s view, the second a deliberate act. On his view carrying forbids the courtyard whether unwitting or deliberate. Rabbi Yehuda distinguishes: a deliberate act forbids it and an unwitting one does not. -/
namespace Talmud.RenouncedRightsThenCarried
open Catalog

def words : List String := ["מאימתי", "נותנין", "רשות", "ב\"ש", "אומרים", "מבעוד", "יום", "וב\"ה", "אומרים", "משחשיכה", "מי", "שנתן", "רשותו", "והוציא", "בין", "בשוגג", "בין", "במזיד", "ה\"ז", "אוסר", "דברי", "ר'", "מאיר", "ר'", "יהודה", "אומר", "במזיד", "אוסר", "בשוגג", "אינו", "אוסר:"]

abbrev forbids (meirView deliberate : Bool) : Bool := deliberate || meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 21).take 2 = ["ר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 4 = ["בין", "בשוגג", "בין", "במזיד"]) ∧
    (forbids true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 4 = ["במזיד", "אוסר", "בשוגג", "אינו"]) ∧
    (forbids false true = true ∧ forbids false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RenouncedRightsThenCarried
