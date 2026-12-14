import VerifiedTalmud.Catalog
/-! 102a:9–10. The record lists the two named in the verse. Pharaoh and Reish Lakish appear in the passage and are not on that list. The flag marks the blow that Reish Lakish says Moses gave before leaving. -/
namespace Talmud.MosesAmongPriests
open Catalog

def paragraph9 : List String := ["מאי", "ואומר", "וכי", "תימא", "לדורות", "הוא", "דכתיב", "ואומר", "משה", "ואהרן", "בכהניו"]
def paragraph10 : List String := ["וכל", "חרון", "אף", "שבתורה", "נאמר", "בו", "רושם", "והכתיב", "(שמות", "יא,", "ח)", "ויצא", "(משה)", "מעם", "פרעה", "בחרי", "אף", "ולא", "א\"ל", "ולא", "מידי", "אמר", "ר\"ל", "סטרו", "ויצא"]

def words : List String := paragraph9 ++ paragraph10
abbrev listed (p : Person) : Bool := p = «moses» || p = «aaron»
abbrev markFound (struck : Bool) := struck

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 7).take 2 = ["ואומר", "משה"]) else
  if p = «aaron» then decide ((words.drop 9).take 1 = ["ואהרן"]) else
  if p = «pharaoh» then decide ((words.drop 25).take 1 = ["פרעה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 33).take 1 = ["ר\"ל"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 3 = ["משה", "ואהרן", "בכהניו"]) ∧
    (listed «moses» = true ∧ listed «aaron» = true ∧ listed «pharaoh» = false ∧ listed «rabbi-shimon-b-lakish» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 34).take 2 = ["סטרו", "ויצא"]) ∧
    (markFound s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MosesAmongPriests
