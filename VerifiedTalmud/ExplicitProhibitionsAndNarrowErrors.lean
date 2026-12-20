import VerifiedTalmud.Catalog
/-! 4a:15, 4a:16, 4a:17. Rav Yehuda reports Shmuel’s exclusion of errors contradicting explicit text. Reading the plural as covering both modes defeats precisely the proposed permission for the second mode. This attempt narrows permission to an initial act in the second mode. Its failure to distinguish the woman observing a day from an ordinary menstruant prompts the next reply. The first erroneous reading confines the initial-stage rule to menstruation. The other counts daytime discharges alone. Fix the nonmenstrual case. In daylight an initial act separates these readings, and at night a completed act does. -/
namespace Talmud.ExplicitProhibitionsAndNarrowErrors
open Catalog

def paragraph15 : List String := ["דאמרי", "כדרכה", "אסירא", "שלא", "כדרכה", "שריא", "הא", "כתיב", "משכבי", "אשה"]
def paragraph16 : List String := ["דאמרי", "כדרכה", "אסור", "אפי'", "העראה", "בשלא", "כדרכה", "גמר", "ביאה", "הוא", "דאסור", "אבל", "העראה", "שריא", "אי", "הכי", "אפי'", "נדה", "נמי"]
def paragraph17 : List String := ["אלא", "לעולם", "כדרכה", "ודאמרי", "העראה", "באשה", "דוה", "הוא", "דכתיבא", "ואיבעית", "אימא", "דאמרי", "זבה", "לא", "הויא", "אלא", "ביממי", "דכתיב", "כל", "ימי", "זובה"]
def context4ap12 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "אין", "ב\"ד", "חייבין", "עד", "שיורו", "בדבר", "שאין", "הצדוקין", "מודין", "בו", "אבל", "בדבר", "שהצדוקין", "מודין", "בו", "פטורין", "מאי", "טעמא", "זיל", "קרי", "בי", "רב", "הוא"]
def context4ap13 : List String := ["תנן", "יש", "נדה", "בתורה", "אבל", "הבא", "על", "שומרת", "יום", "כנגד", "יום", "פטור", "ואמאי", "שומרת", "יום", "כנגד", "יום", "הא", "כתי'", "וספרה", "לה", "מלמד", "שסופרת", "אחד", "לאחד"]
def words : List String := paragraph15 ++ paragraph16 ++ paragraph17

def proposed (usual : Bool) := usual
def explicitBan (usual : Bool) := usual || !usual
def initialBan (usual complete : Bool) := usual || complete
def disputedStart (menstrual initialOnly : Bool) := menstrual || !initialOnly
def disputedDischarge (daytime : Bool) := daytime

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context4ap12.drop 3).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context4ap12.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem bothModes (u : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 1).take 9 = ["כדרכה", "אסירא", "שלא", "כדרכה", "שריא", "הא", "כתיב", "משכבי", "אשה"]) ∧
    (proposed u ≠ explicitBan u ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem narrower (u c : Bool) :
    ((context4ap13.drop 7).take 4 = ["שומרת", "יום", "כנגד", "יום"] ∧
     (words.drop 17).take 12 = ["גמר", "ביאה", "הוא", "דאסור", "אבל", "העראה", "שריא", "אי", "הכי", "אפי'", "נדה", "נמי"]) ∧
    (initialBan u c = false ↔ u = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases c <;> decide

theorem alternatives (i d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (context4ap13.drop 7).take 4 = ["שומרת", "יום", "כנגד", "יום"] ∧
     (words.drop 33).take 5 = ["העראה", "באשה", "דוה", "הוא", "דכתיבא"] ∧
     (words.drop 41).take 5 = ["זבה", "לא", "הויא", "אלא", "ביממי"]) ∧
    (disputedStart false i ≠ disputedDischarge d ↔ i = d) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> decide

end Talmud.ExplicitProhibitionsAndNarrowErrors
