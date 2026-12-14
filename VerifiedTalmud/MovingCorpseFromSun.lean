import VerifiedTalmud.Catalog
/-! 43b:7–8. The first flag records a loaf or child, the second the view that indirect moving counts as moving. Without a loaf or child, permission depends only on the status of indirect moving. -/
namespace Talmud.MovingCorpseFromSun
open Catalog

def paragraph7 : List String := ["איתמר", "מת", "המוטל", "בחמה", "רב", "יהודה", "אמר", "שמואל", "הופכו", "ממטה", "למטה", "רב", "חנינא", "בר", "שלמיא", "משמיה", "דרב", "אמר", "מניח", "עליו", "ככר", "או", "תינוק", "ומטלטלו", "היכא", "דאיכא", "ככר", "או", "תינוק", "כולי", "עלמא", "לא", "פליגי", "דשרי", "כי", "פליגי", "דלית", "ליה", "מ\"ס", "טלטול", "מן", "הצד", "שמיה", "טלטול", "ומ\"ס", "לא", "שמיה", "טלטול"]
def paragraph8 : List String := ["לימא", "כתנאי", "אין", "מצילין", "את", "המת", "מפני", "הדליקה", "אמר", "ר'", "יהודה", "בן", "לקיש", "שמעתי", "שמצילין", "את", "המת", "מפני", "הדליקה", "היכי", "דמי", "אי", "דאיכא", "ככר", "או", "תינוק", "מ\"ט", "דתנא", "קמא", "אי", "דליכא", "מ\"ט", "דר'", "יהודה", "בן", "לקיש", "אלא", "לאו", "בטלטול", "מן", "הצד", "פליגי", "דמר", "סבר", "טלטול", "מן", "הצד", "שמיה", "טלטול", "ומ\"ס", "לא", "שמיה", "טלטול", "לא", "דכ\"ע", "טלטול", "מן", "הצד", "שמיה", "טלטול", "והיינו", "טעמא", "דר'", "יהודה", "בן", "לקיש", "דמתוך", "שאדם", "בהול", "על", "מתו"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayMove (loafOrChild sideMoveCounts : Bool) := loafOrChild || !sideMoveCounts

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 3 = ["יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  if p = «rav-chananiyah-b-shelemya» then decide ((words.drop 12).take 3 = ["חנינא", "בר", "שלמיא"]) else
  if p = «rav» then decide ((words.drop 15).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 24).take 10 = ["היכא", "דאיכא", "ככר", "או", "תינוק", "כולי", "עלמא", "לא", "פליגי", "דשרי"]) ∧
    (mayMove true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 39).take 5 = ["טלטול", "מן", "הצד", "שמיה", "טלטול"]) ∧
    (mayMove false s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MovingCorpseFromSun
