import VerifiedTalmud.Catalog
/-! 10b:2–4. If God guides sinners on the way, all the more the righteous. The flags mark a righteous man and a sinner. Two killers without witnesses meet at one inn: the deliberate killer is killed, and the accidental killer, falling on him from a ladder, goes into exile. The flag marks the deliberate killer. -/
namespace Talmud.TwoKillersAtOneInn
open Catalog

def paragraph2 : List String := ["רב", "חמא", "בר", "חנינא", "פתח", "לה", "פתחא", "להאי", "פרשתא", "מהכא", "(תהלים", "כה,", "ח)", "טוב", "וישר", "ה'", "על", "כן", "יורה", "חטאים", "בדרך", "אם", "לחטאים", "יורה", "ק\"ו", "לצדיקים"]
def paragraph3 : List String := ["ר\"ש", "בן", "לקיש", "פתח", "לה", "פתחא", "להאי", "פרשתא", "מהכא", "(שמות", "כא,", "יג)", "ואשר", "לא", "צדה", "והאלהים", "אנה", "לידו", "וגו'", "(שמואל", "א", "כד,", "יד)", "כאשר", "יאמר", "משל", "הקדמוני", "מרשעים", "יצא", "רשע", "וגו'"]
def paragraph4 : List String := ["במה", "הכתוב", "מדבר", "בשני", "בני", "אדם", "שהרגו", "את", "הנפש", "אחד", "הרג", "בשוגג", "ואחד", "הרג", "במזיד", "לזה", "אין", "עדים", "ולזה", "אין", "עדים", "הקב\"ה", "מזמינן", "לפונדק", "אחד", "זה", "שהרג", "במזיד", "יושב", "תחת", "הסולם", "וזה", "שהרג", "בשוגג", "יורד", "בסולם", "ונפל", "עליו", "והרגו", "זה", "שהרג", "במזיד", "נהרג", "וזה", "שהרג", "בשוגג", "גולה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev guided (righteous sinner : Bool) := righteous || sinner
abbrev executed (intentional : Bool) := intentional
abbrev exiled (intentional : Bool) := !intentional

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 0).take 5 = ["רב", "חמא", "בר", "חנינא", "פתח"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 27).take 3 = ["בן", "לקיש", "פתח"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 8 = ["על", "כן", "יורה", "חטאים", "בדרך", "אם", "לחטאים", "יורה"]) ∧
    (guided true s = true ∧ guided r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 96).take 4 = ["זה", "שהרג", "במזיד", "נהרג"]) ∧
    (executed i = !(exiled i) ∧ (exiled i = true ↔ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoKillersAtOneInn
