import VerifiedTalmud.Catalog
/-! 17a:12–13. He took a purse of dinars and crossed seven rivers to reach her. The variable counts the rivers crossed; none remain once he has crossed seven. He asked the mountains and hills, then heaven and earth, to pray for him; each pair answered that it must first pray for itself. Two appeals in this paragraph, two refusals, so no intercessor is left. -/
namespace Talmud.SevenRiversAndTheRefusingHills
open Catalog

def paragraph12 : List String := ["ומעבירה", "לא", "והתניא", "אמרו", "עליו", "על", "ר\"א", "בן", "דורדיא", "שלא", "הניח", "זונה", "אחת", "בעולם", "שלא", "בא", "עליה", "פעם", "אחת", "שמע", "שיש", "זונה", "אחת", "בכרכי", "הים", "והיתה", "נוטלת", "כיס", "דינרין", "בשכרה", "נטל", "כיס", "דינרין", "והלך", "ועבר", "עליה", "שבעה", "נהרות", "בשעת", "הרגל", "דבר", "הפיחה", "אמרה", "כשם", "שהפיחה", "זו", "אינה", "חוזרת", "למקומה", "כך", "אלעזר", "בן", "דורדיא", "אין", "מקבלין", "אותו", "בתשובה"]
def paragraph13 : List String := ["הלך", "וישב", "בין", "שני", "הרים", "וגבעות", "אמר", "הרים", "וגבעות", "בקשו", "עלי", "רחמים", "אמרו", "לו", "עד", "שאנו", "מבקשים", "עליך", "נבקש", "על", "עצמנו", "שנאמר", "(ישעיהו", "נד,", "י)", "כי", "ההרים", "ימושו", "והגבעות", "תמוטינה", "אמר", "שמים", "וארץ", "בקשו", "עלי", "רחמים", "אמרו", "עד", "שאנו", "מבקשים", "עליך", "נבקש", "על", "עצמנו", "שנאמר", "(ישעיהו", "נא,", "ו)", "כי", "שמים", "כעשן", "נמלחו", "והארץ", "כבגד", "תבלה"]

def words : List String := paragraph12 ++ paragraph13
abbrev riversLeft (crossed : Nat) : Nat := 7 - crossed
abbrev intercessors (asked refused : Nat) : Nat := asked - refused

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-dordaya» then decide ((words.drop 50).take 3 = ["אלעזר", "בן", "דורדיא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-elazar-b-dordaya» = true ∧
     (words.drop 34).take 4 = ["ועבר", "עליה", "שבעה", "נהרות"]) ∧
    (riversLeft n = 0 ↔ n ≥ 7) := by
  refine ⟨by decide, ?_⟩
  unfold riversLeft
  omega

theorem consequence  :
    (inPassage «rabbi-elazar-b-dordaya» = true ∧
     (words.drop 71).take 7 = ["עד", "שאנו", "מבקשים", "עליך", "נבקש", "על", "עצמנו"]) ∧
    (intercessors 2 2 = 0 ∧ intercessors 2 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenRiversAndTheRefusingHills
