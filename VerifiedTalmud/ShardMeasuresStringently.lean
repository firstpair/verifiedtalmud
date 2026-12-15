import VerifiedTalmud.Catalog
/-! 55a:3–5. In quarter-logs, with a se’a of 24 logs: up to a se’a a quarter-log (1); above it, up to and including two se’a (48), half a log (2). The first flag marks a Sages’ measure, the second the bean-size for stains. All are read stringently except that one. -/
namespace Talmud.ShardMeasuresStringently
open Catalog

def paragraph3 : List String := ["ת\"ש", "מסאה", "ועד", "סאתים", "בחצי", "לוג", "מאי", "לאו", "סאתים", "כלמטה", "לא", "סאתים", "כלמעלה"]
def paragraph4 : List String := ["והתניא", "לוג", "כלמטה", "סאה", "כלמטה", "סאתים", "כלמטה"]
def paragraph5 : List String := ["התם", "לחומרא", "דא\"ר", "אבהו", "א\"ר", "יוחנן", "כל", "שיעורי", "חכמים", "להחמיר", "חוץ", "מכגריס", "של", "כתמים", "להקל"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev needed (logs : Nat) : Nat := if logs ≤ 24 then 1 else 2
abbrev stringent (sagesMeasure stainBean : Bool) : Bool := sagesMeasure && !stainBean

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 23).take 1 = ["אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 5 = ["מסאה", "ועד", "סאתים", "בחצי", "לוג"]) ∧
    (needed 24 = 1 ∧ needed 30 = 2 ∧ needed 48 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 9 = ["כל", "שיעורי", "חכמים", "להחמיר", "חוץ", "מכגריס", "של", "כתמים", "להקל"]) ∧
    (stringent m b = true ↔ m = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

end Talmud.ShardMeasuresStringently
