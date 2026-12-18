import VerifiedTalmud.Catalog
/-! 37a:6. Rabbi Yehuda at 37a:3 describes Nahshon entering first. The reward here belongs to his tribe. Compare entry times against a competing tribe. In Rabbi Yehuda’s account, model Nahshon’s priority against the earliest rival. A tie loses strict priority. -/
namespace Talmud.TheSeaAndJudahsPriority
open Catalog

def words : List String := ["לפיכך", "זכה", "יהודה", "לעשות", "ממשלה", "בישראל", "שנאמר", "(תהלים", "קיד,", "ב)", "היתה", "יהודה", "לקדשו", "ישראל", "ממשלותיו", "מה", "טעם", "היתה", "יהודה", "לקדשו", "וישראל", "ממשלותיו", "משום", "דהים", "ראה", "וינוס"]

def context37ap3 : List String := ["אמר", "לו", "רבי", "יהודה", "לא", "כך", "היה", "מעשה", "אלא", "זה", "אומר", "אין", "אני", "יורד", "תחילה", "לים", "וזה", "אומר", "אין", "אני", "יורד", "תחילה", "לים", "קפץ", "נחשון", "בן", "עמינדב", "וירד", "לים", "תחילה", "שנאמר", "(הושע", "יב,", "א)", "סבבוני", "בכחש", "אפרים", "ובמרמה", "בית", "ישראל", "ויהודה", "עוד", "רד", "עם", "אל"]
abbrev first2090 (entry other : Nat) := entry < other
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context37ap3.drop 2).take 2 = ["רבי", "יהודה"]) else
  if p = «nachshon-ben-aminadav» then decide ((context37ap3.drop 24).take 3 = ["נחשון", "בן", "עמינדב"]) else
  false

theorem textualCase (n t : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «nachshon-ben-aminadav» = true ∧
     (words.drop 0).take 6 = ["לפיכך", "זכה", "יהודה", "לעשות", "ממשלה", "בישראל"]) ∧
    (first2090 n t → ¬ first2090 t n) := by
  refine ⟨by decide, ?_⟩
  unfold first2090
  omega

theorem consequence (n d t : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «nachshon-ben-aminadav» = true ∧
     (words.drop 15).take 11 = ["מה", "טעם", "היתה", "יהודה", "לקדשו", "וישראל", "ממשלותיו", "משום", "דהים", "ראה", "וינוס"]) ∧
    (first2090 (n+d) t ↔ d < t-n) := by
  refine ⟨by decide, ?_⟩
  unfold first2090
  omega

end Talmud.TheSeaAndJudahsPriority
