import VerifiedTalmud.Catalog
/-! 9b:10–12. The flag marks shade exceeding sun in the upper roofing and the number is its height in cubits. Rabbi Yirmeya: both are valid when the lower roofing lets in more sun than shade and the upper has more shade and stands within twenty cubits; roofing without enough shade is never valid. When both roofings have more shade than sun and the upper stands above twenty cubits, the upper is too high and the lower is a sukka under a sukka. -/
namespace Talmud.SukkaAboveSukkaWithinTwenty
open Catalog

def paragraph10 : List String := ["אמר", "ר'", "ירמיה", "פעמים", "ששתיהן", "כשירות", "פעמים", "ששתיהן", "פסולות", "פעמים", "שתחתונה", "כשרה", "והעליונה", "פסולה", "פעמים", "שתחתונה", "פסולה", "והעליונה", "כשרה"]
def paragraph11 : List String := ["פעמים", "ששתיהן", "כשירות", "היכי", "דמי", "כגון", "שתחתונה", "חמתה", "מרובה", "מצלתה", "והעליונה", "צלתה", "מרובה", "מחמתה", "וקיימא", "עליונה", "בתוך", "עשרים"]
def paragraph12 : List String := ["פעמים", "ששתיהן", "פסולות", "היכי", "דמי", "כגון", "דתרוייהו", "צלתן", "מרובה", "מחמתן", "וקיימא", "עליונה", "למעלה", "מעשרים", "אמה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev upperValid (shadeExceeds : Bool) (height : Nat) : Bool := shadeExceeds && decide (height ≤ 20)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["ר'", "ירמיה"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 3 = ["פעמים", "ששתיהן", "כשירות"]) ∧
    (upperValid true 15 = true ∧ upperValid false h = false) := by
  refine ⟨by decide, ?_⟩
  simp [upperValid]

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 47).take 5 = ["וקיימא", "עליונה", "למעלה", "מעשרים", "אמה"]) ∧
    (upperValid true 25 = false ∧ upperValid true 20 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SukkaAboveSukkaWithinTwenty
