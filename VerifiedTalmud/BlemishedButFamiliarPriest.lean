import VerifiedTalmud.Catalog
/-! 24b:13–14. The first flag says something on him draws people’s gaze, the second that the townspeople are used to him. Blind in one eye, he may not, unless he is familiar in his town. Rabbi Yehuda (ר״י, citing the mishna, where the name is spelled out) forbids it, but if most townspeople do that work they will not stare, so he may. Only a gaze-drawing priest whom they are not used to is barred. -/
namespace Talmud.BlemishedButFamiliarPriest
open Catalog

def paragraph13 : List String := ["א\"ר", "יוחנן", "סומא", "באחת", "מעיניו", "לא", "ישא", "את", "כפיו", "והא", "ההוא", "דהוה", "בשיבבותיה", "דרבי", "יוחנן", "דהוה", "פריס", "ידיה", "ההוא", "דש", "בעירו", "הוה", "תניא", "נמי", "הכי", "סומא", "באחת", "מעיניו", "לא", "ישא", "את", "כפיו", "ואם", "היה", "דש", "בעירו", "מותר:"]
def paragraph14 : List String := ["ר\"י", "אומר", "מי", "שהיו", "ידיו", "צבועות", "לא", "ישא", "את", "כפיו:", "תנא", "אם", "רוב", "אנשי", "העיר", "מלאכתן", "בכך", "מותר:"]

def words : List String := paragraph13 ++ paragraph14
abbrev mayBless (attractsGaze familiar : Bool) : Bool := !attractsGaze || familiar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 37).take 2 = ["ר\"י", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 7 = ["סומא", "באחת", "מעיניו", "לא", "ישא", "את", "כפיו"]) ∧
    (mayBless true false = false ∧ mayBless true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 48).take 7 = ["אם", "רוב", "אנשי", "העיר", "מלאכתן", "בכך", "מותר:"]) ∧
    (mayBless a b = false ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BlemishedButFamiliarPriest
