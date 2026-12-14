import VerifiedTalmud.Catalog
/-! 58b:4–5. Every tenth counted under the rod is marked with red paint: the tenth and the twentieth, not the ninth. Not according to the first tanna; Rabbi Yosei son of Rabbi Yehuda says it is tithe. Flags: counted, Rabbi Yosei son of Rabbi Yehuda’s view. -/
namespace Talmud.TenthUnderTheRod
open Catalog

def paragraph4 : List String := ["מתני׳", "באי", "זה", "צד", "מעשרין", "כונסן", "לדיר", "ועושה", "להם", "פתח", "קטן", "כדי", "שלא", "יהו", "שנים", "יכולין", "לצאת", "כאחת", "ומונין", "א'", "ב'", "ג'", "ד'", "ה'", "ו'", "ז'", "ח'", "ט'", "והיוצא", "עשירי", "סוקר", "בסיקרא", "ואומר", "ה\"ז", "מעשר", "לא", "סקרו", "בסיקרא", "ולא", "מנאן", "בשבט", "או", "שמנאן", "רבוצים", "או", "עומדים", "הרי", "אלו", "מתעשרין"]
def paragraph5 : List String := ["היה", "לו", "מאה", "ונטל", "עשרה", "עשרה", "ונטל", "אחד", "אין", "זה", "מעשר", "רבי", "יוסי", "בר'", "יהודה", "אומר", "מעשר", "קפץ", "אחד", "מן", "המנויין", "לתוכן", "הרי", "אלו", "פטורין", "מן", "המעושרין", "לתוכן", "כולם", "ירעו", "עד", "שיסתאבו", "ויאכלו", "במומן", "לבעלים:"]

def words : List String := paragraph4 ++ paragraph5
abbrev isTithe (position : Nat) : Bool := position % 10 == 0
abbrev valid (counted yoseView : Bool) : Bool := counted || yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 61).take 4 = ["יוסי", "בר'", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 28).take 4 = ["והיוצא", "עשירי", "סוקר", "בסיקרא"]) ∧
    (isTithe 10 = true ∧ isTithe 20 = true ∧ isTithe 9 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 54).take 6 = ["עשרה", "ונטל", "אחד", "אין", "זה", "מעשר"]) ∧
    (valid false false = false ∧ valid c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TenthUnderTheRod
