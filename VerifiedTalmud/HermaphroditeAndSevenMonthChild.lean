import VerifiedTalmud.Catalog
/-! 135a:2–4. The first flag marks a child born circumcised and the second the view of Beit Shammai. Both schools require drawing covenantal blood from one born circumcised; for a convert already circumcised only Beit Shammai require it. Rabbi Yehuda in ¶2 is the Tanna Rabbi Yehuda bar Ilai. The first flag marks a child born after seven months and the second that this is certain. Shabbat is desecrated for a certain seven-month child, not for an eight-month child nor for a doubtful one. -/
namespace Talmud.HermaphroditeAndSevenMonthChild
open Catalog

def paragraph2 : List String := ["רבי", "יהודה", "אומר", "אנדרוגינוס", "דוחה", "את", "השבת", "וענוש", "כרת", "ערלתו", "ודאי", "דוחה", "את", "השבת", "ולא", "נולד", "בין", "השמשות", "דוחה", "את", "השבת", "ערלתו", "ודאי", "דוחה", "את", "השבת", "ולא", "נולד", "כשהוא", "מהול", "דוחה", "את", "השבת", "שב\"ש", "אומרים", "צריך", "להטיף", "ממנו", "דם", "ברית", "וב\"ה", "אומרים", "אינו", "צריך"]
def paragraph3 : List String := ["א\"ר", "שמעון", "בן", "אלעזר", "לא", "נחלקו", "ב\"ש", "וב\"ה", "על", "נולד", "כשהוא", "מהול", "שצריך", "להטיף", "ממנו", "דם", "ברית", "מפני", "שערלה", "כבושה", "היא", "על", "מה", "נחלקו", "על", "גר", "שנתגייר", "כשהוא", "מהול", "שבית", "שמאי", "אומרים", "צריך", "להטיף", "ממנו", "דם", "ברית", "ובה\"א", "א\"צ", "להטיף", "ממנו", "דם", "ברית:"]
def paragraph4 : List String := ["אמר", "מר", "ולא", "ספק", "דוחה", "את", "השבת", "לאתויי", "מאי", "לאתויי", "הא", "דתנו", "רבנן", "בן", "שבעה", "מחללין", "עליו", "את", "השבת", "ובן", "ח'", "אין", "מחללין", "עליו", "את", "השבת", "ספק", "בן", "ז'", "ספק", "בן", "ח'", "אין", "מחללין", "עליו", "את", "השבת"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mustDrip (bornCircumcised shammaiView : Bool) := bornCircumcised || shammaiView
abbrev desecrateFor (sevenMonth certain : Bool) := sevenMonth && certain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 45).take 3 = ["שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 68).take 5 = ["על", "גר", "שנתגייר", "כשהוא", "מהול"]) ∧
    (mustDrip true s = true ∧ mustDrip false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 100).take 6 = ["בן", "שבעה", "מחללין", "עליו", "את", "השבת"]) ∧
    (desecrateFor s c = true ↔ s = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.HermaphroditeAndSevenMonthChild
