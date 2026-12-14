import VerifiedTalmud.Catalog
/-! 11a:7–8. They are written, but one point needed Rabbi’s derivation. The first flag says the law is written, the second that the verse leaves it ambiguous. “Giving” is said here and in the verse above it; there it means money, so here too it means money. The first flag says the shared word appears, the second that the source case is monetary. -/
namespace Talmud.RabbiLifeForLifeMoney
open Catalog

def paragraph7 : List String := ["דינין:", "מיכתב", "כתיבן", "לא", "נצרכא", "אלא", "לכדרבי"]
def paragraph8 : List String := ["דתניא", "רבי", "אומר", "(שמות", "כא,", "כג)", "נפש", "תחת", "נפש", "ממון", "אתה", "אומר", "ממון", "או", "אינו", "אלא", "נפש", "ממש", "נאמרה", "נתינה", "למטה", "ונאמרה", "נתינה", "למעלה", "מה", "להלן", "ממון", "אף", "כאן", "ממון:"]

def words : List String := paragraph7 ++ paragraph8
abbrev needsSupport (written ambiguous : Bool) : Bool := !written || ambiguous
abbrev learnsMoney (sharedWord sourceMonetary : Bool) : Bool := sharedWord && sourceMonetary

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 3 = ["דתניא", "רבי", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 6 = ["מיכתב", "כתיבן", "לא", "נצרכא", "אלא", "לכדרבי"]) ∧
    (needsSupport true true = true ∧ needsSupport true false = false ∧ needsSupport false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 25).take 11 = ["נאמרה", "נתינה", "למטה", "ונאמרה", "נתינה", "למעלה", "מה", "להלן", "ממון", "אף", "כאן"]) ∧
    (learnsMoney true true = true ∧ learnsMoney false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbiLifeForLifeMoney
