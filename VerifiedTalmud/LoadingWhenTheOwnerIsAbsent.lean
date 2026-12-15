import VerifiedTalmud.Catalog
/-! 31a:19–20. The doubled verb “you shall surely unload” includes the case where the owner is absent. The first flag is that the owner is present; the second the doubled verb. The doubled verb “you shall surely lift” likewise includes the owner’s absence. The first flag is that the owner is present; the second the doubled verb. -/
namespace Talmud.LoadingWhenTheOwnerIsAbsent
open Catalog

def paragraph19 : List String := ["(שמות", "כג,", "ה)", "עזב", "תעזוב", "עמו", "אין", "לי", "אלא", "בעליו", "עמו", "שאין", "בעליו", "עמו", "מנין", "ת\"ל", "עזב", "תעזוב", "מ\"מ"]
def paragraph20 : List String := ["(דברים", "כב,", "ד)", "הקם", "תקים", "עמו", "אין", "לי", "אלא", "בעליו", "עמו", "שאין", "בעליו", "עמו", "מנין", "ת\"ל", "הקם", "תקים", "מ\"מ"]

def words : List String := paragraph19 ++ paragraph20
abbrev mustHelp (ownerPresent doubledVerb : Bool) : Bool := ownerPresent || doubledVerb

theorem textualCase (d : Bool) :
    ((words.drop 6).take 12 = ["אין", "לי", "אלא", "בעליו", "עמו", "שאין", "בעליו", "עמו", "מנין", "ת\"ל", "עזב", "תעזוב"]) ∧
    (mustHelp false true = true ∧ mustHelp false false = false ∧ mustHelp true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 22).take 8 = ["הקם", "תקים", "עמו", "אין", "לי", "אלא", "בעליו", "עמו"]) ∧
    (mustHelp true d = true ∧ mustHelp false true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LoadingWhenTheOwnerIsAbsent
