import VerifiedTalmud.Catalog
/-! 72a:13–14. The first flag is Rav Huna’s view, the second that the husband said “if I die”. On his view such a widow performs ḥalitza. The first flag is Rav Huna’s reading, the second that she would otherwise be free for levirate marriage. On his reading she is forbidden to others and to the yavam alike. -/
namespace Talmud.IfIDieAndHalitzaForRavHuna
open Catalog

def paragraph13 : List String := ["זה", "גיטך", "אם", "מתי", "לא", "אמר", "כלום:", "אמר", "רב", "הונא", "וחולצת"]
def paragraph14 : List String := ["והא", "לא", "אמר", "כלום", "קתני", "לא", "אמר", "כלום", "דאסירא", "לעלמא", "וליבם", "נמי", "אסירא"]

def words : List String := paragraph13 ++ paragraph14
abbrev halitzaRequired (hunaView saidIfIDie : Bool) : Bool := hunaView && saidIfIDie
abbrev permittedToYavam (hunaReading wouldBeFree : Bool) : Bool := !hunaReading && wouldBeFree

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 8).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 7).take 4 = ["אמר", "רב", "הונא", "וחולצת"]) ∧
    (halitzaRequired true s = s ∧ halitzaRequired false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 19).take 5 = ["דאסירא", "לעלמא", "וליבם", "נמי", "אסירא"]) ∧
    (permittedToYavam true w = false ∧ permittedToYavam false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.IfIDieAndHalitzaForRavHuna
