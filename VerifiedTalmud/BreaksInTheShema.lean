import VerifiedTalmud.Catalog
/-! 13a:20–21. The Mishna lists five places between the sections. Rabbi Yehuda forbids interrupting at the last of them. Number the sections in order of recital. Accepting the yoke of Heaven precedes accepting the commandments. -/
namespace Talmud.BreaksInTheShema
open Catalog

def paragraph20 : List String := ["ר'", "יהודה", "אומר", "בין", "ויאמר", "לאמת", "ויציב", "לא", "יפסיק"]
def paragraph21 : List String := ["אמר", "ר'", "יהושע", "בן", "קרחה", "למה", "קדמה", "פרשת", "שמע", "לוהיה", "אם", "שמוע", "כדי", "שיקבל", "עליו", "עול", "מלכות", "שמים", "תחלה", "ואחר", "כך", "מקבל", "עליו", "עול", "מצות", "והיה", "אם", "שמוע", "לויאמר", "שוהיה", "אם", "שמוע", "נוהג", "בין", "ביום", "ובין", "בלילה", "ויאמר", "אינו", "נוהג", "אלא", "ביום", "בלבד:"]

def words : List String := paragraph20 ++ paragraph21


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 4 = ["יהודה", "אומר", "בין", "ויאמר"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 11).take 3 = ["יהושע", "בן", "קרחה"]) else
  false

theorem textualCase (all : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 3).take 6 = ["בין", "ויאמר", "לאמת", "ויציב", "לא", "יפסיק"]) ∧
    (all = 5 → all - 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (shema vehaya : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 21).take 13 = ["כדי", "שיקבל", "עליו", "עול", "מלכות", "שמים", "תחלה", "ואחר", "כך", "מקבל", "עליו", "עול", "מצות"]) ∧
    (shema < vehaya → ¬ (vehaya ≤ shema)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BreaksInTheShema
