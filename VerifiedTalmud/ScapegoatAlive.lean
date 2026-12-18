import VerifiedTalmud.Catalog
/-! 65a:9–10. The house of Rabbi Yannai: until the other goat’s blood is presented. The flag says whether it has been presented. It need not. -/
namespace Talmud.ScapegoatAlive
open Catalog

def paragraph9 : List String := ["אלא", "מת", "המשתלח", "אמאי", "ישפך", "הדם", "הא", "איתעביד", "ליה", "מצותיה"]
def paragraph10 : List String := ["אמרי", "דבי", "ר'", "ינאי", "אמר", "קרא", "(ויקרא", "טז,", "י)", "יעמד", "חי", "לפני", "ה'", "לכפר", "עד", "מתי", "יהא", "זקוק", "להיות", "חי", "עד", "שעת", "מתן", "דמים", "של", "חבירו"]

def words : List String := paragraph9 ++ paragraph10
abbrev mustLive2293 (blockPresented : Bool) := !blockPresented

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 11).take 3 = ["דבי", "ר'", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 19).take 5 = ["יעמד", "חי", "לפני", "ה'", "לכפר"]) ∧
    (mustLive2293 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 30).take 6 = ["עד", "שעת", "מתן", "דמים", "של", "חבירו"]) ∧
    (mustLive2293 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScapegoatAlive
