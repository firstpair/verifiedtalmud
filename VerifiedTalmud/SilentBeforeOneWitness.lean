import VerifiedTalmud.Catalog
/-! 65b:11–13. Abaye rules that silence makes the witness credible. The second flag marks an explicit denial, which is absent here. Abaye derives his rule from the teaching that exempts the one who denies. Paragraph 13 only opens his third case. -/
namespace Talmud.SilentBeforeOneWitness
open Catalog

def paragraph11 : List String := ["אמר", "אביי", "אמר", "לו", "עד", "אחד", "אכלת", "חלב", "והלה", "שותק", "נאמן", "ותנא", "תונא", "אמר", "לו", "עד", "אחד", "אכלת", "חלב", "והלה", "אומר", "לא", "אכלתי", "פטור", "טעמא", "דאמר", "לא", "הא", "אישתיק", "מהימן"]
def paragraph12 : List String := ["ואמר", "אביי", "אמר", "לו", "עד", "אחד", "נטמאו", "טהרותיך", "והלה", "שותק", "נאמן", "ותנא", "תונא", "עד", "אחד", "אומר", "נטמאו", "והלה", "אומר", "לא", "נטמאו", "פטור", "טעמא", "דאמר", "לא", "הא", "אישתיק", "מהימן"]
def paragraph13 : List String := ["ואמר", "אביי", "אמר", "לו", "עד", "אחד"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev witnessBelieved (silent denies : Bool) := silent && !denies

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 5 = ["אכלת", "חלב", "והלה", "שותק", "נאמן"]) ∧
    (witnessBelieved s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 47).take 5 = ["והלה", "אומר", "לא", "נטמאו", "פטור"]) ∧
    (witnessBelieved s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SilentBeforeOneWitness
