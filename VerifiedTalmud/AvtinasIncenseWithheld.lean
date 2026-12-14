import VerifiedTalmud.Catalog
/-! 38a:12–13. The flags mark the coming destruction of the Temple and the risk that an unworthy man would use the craft for idol worship. Both together explain the refusal. The first flag marks God’s honor, the second the withheld craft. God’s honor remains in its place, while theirs was diminished. -/
namespace Talmud.AvtinasIncenseWithheld
open Catalog

def paragraph12 : List String := ["אמרו", "להם", "חכמים", "מה", "ראיתם", "שלא", "ללמד", "אמרו", "יודעין", "היו", "של", "בית", "אבא", "שבית", "זה", "עתיד", "ליחרב", "אמרו", "שמא", "ילמוד", "אדם", "שאינו", "מהוגן", "וילך", "ויעבוד", "עבודת", "כוכבים", "בכך", "ועל", "דבר", "זה", "מזכירין", "אותן", "לשבח", "מעולם", "לא", "יצאת", "כלה", "מבושמת", "מבתיהן", "וכשנושאין", "אשה", "ממקום", "אחר", "מתנין", "עמה", "שלא", "תתבסם", "שלא", "יאמרו", "ממעשה", "הקטורת", "מתבסמין", "לקיים", "מה", "שנא'", "והייתם", "נקיים", "מה'", "ומישראל"]
def paragraph13 : List String := ["תניא", "אמר", "ר'", "ישמעאל", "פעם", "אחת", "הייתי", "מהלך", "בדרך", "ומצאתי", "אחד", "מבני", "בניהם", "אמרתי", "לו", "אבותיך", "בקשו", "להרבות", "כבודן", "ורצו", "למעט", "כבוד", "המקום", "עכשיו", "כבוד", "מקום", "במקומו", "ומיעט", "כבודם"]

def words : List String := paragraph12 ++ paragraph13
abbrev withholdJustified (templeToFall misuseRisk : Bool) : Bool := templeToFall && misuseRisk
abbrev honorKept (ofGod withheldCraft : Bool) : Bool := ofGod || !withheldCraft

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 62).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 4 = ["שבית", "זה", "עתיד", "ליחרב"]) ∧
    (withholdJustified true true = true ∧ withholdJustified false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 83).take 6 = ["עכשיו", "כבוד", "מקום", "במקומו", "ומיעט", "כבודם"]) ∧
    (honorKept true w = true ∧ honorKept false true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AvtinasIncenseWithheld
