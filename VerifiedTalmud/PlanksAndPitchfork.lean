import VerifiedTalmud.Catalog
/-! 14a:9–10. A true flag marks the harsh measure. Turning twice returns to the start. A true flag marks the permitting view of Rabbi Yehuda and a false flag the prohibition of Rabbi Meir. -/
namespace Talmud.PlanksAndPitchfork
open Catalog

def paragraph9 : List String := ["א\"ר", "(אליעזר)", "למה", "נמשלה", "תפלתן", "של", "צדיקים", "כעתר", "לומר", "לך", "מה", "עתר", "זה", "מהפך", "את", "התבואה", "בגורן", "ממקום", "למקום", "אף", "תפלתן", "של", "צדיקים", "מהפכת", "דעתו", "של", "הקב\"ה", "ממדת", "אכזריות", "למדת", "רחמנות:"]
def paragraph10 : List String := ["מתני׳", "מסככין", "בנסרים", "דברי", "רבי", "יהודה", "ורבי", "מאיר", "אוסר", "נתן", "עליה", "נסר", "שהוא", "רחב", "ארבעה", "טפחים", "כשרה", "ובלבד", "שלא", "יישן", "תחתיו:"]

def words : List String := paragraph9 ++ paragraph10
abbrev turned (harsh : Bool) := !harsh
abbrev permits (lenient : Bool) := lenient

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 1 = ["יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 38).take 1 = ["מאיר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 27).take 4 = ["ממדת", "אכזריות", "למדת", "רחמנות:"]) ∧
    (turned (turned h) = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 32).take 8 = ["מסככין", "בנסרים", "דברי", "רבי", "יהודה", "ורבי", "מאיר", "אוסר"]) ∧
    (permits a ≠ permits b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PlanksAndPitchfork
