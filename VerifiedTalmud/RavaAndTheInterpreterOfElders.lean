import VerifiedTalmud.Catalog
/-! 134b:8–9. An adult's flesh does not heal quickly, while a baby's heals quickly; the verse speaks of adults. The first flag is a child; the second that he was washed. Rava ruled according to the halakha and fell ill, and said: Why did I need to rule, against the interpreter of the elders? The first flag is that he ruled alone; the second that he fell ill. -/
namespace Talmud.RavaAndTheInterpreterOfElders
open Catalog

def paragraph8 : List String := ["מאי", "אע\"פ", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "משום", "דגדול", "לא", "סליק", "בישרא", "הייא", "קטן", "סליק", "ביה", "בישרא", "הייא"]
def paragraph9 : List String := ["ההוא", "דאתא", "לקמיה", "דרבא", "אורי", "ליה", "כשמעתיה", "איחלש", "רבא", "אמר", "אנא", "בהדי", "תרגימנא", "דסבי", "למה", "לי"]

def words : List String := paragraph8 ++ paragraph9
abbrev fleshHeals (child washed : Bool) : Bool := child || washed
abbrev regrets (ruledAlone fellIll : Bool) : Bool := ruledAlone && fellIll

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 26).take 1 = ["רבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["קטן", "סליק", "ביה", "בישרא", "הייא"]) ∧
    (fleshHeals true w = true ∧ fleshHeals false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 5 = ["אורי", "ליה", "כשמעתיה", "איחלש", "רבא"]) ∧
    (regrets true true = true ∧ regrets r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RavaAndTheInterpreterOfElders
