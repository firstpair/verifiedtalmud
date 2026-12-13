import VerifiedTalmud.Catalog
/-! 71a:15–16. For male servants in this discussion the reply restricts the additional permission to one of the two categories. Compare the narrow and expanded readings after that restriction. Observing a prohibition in the Hebrew category leaves both views possible. A prohibition in both categories identifies the narrower reading. -/
namespace Talmud.GamlielAndTheTwoScopesOfPurchase
open Catalog

def paragraph15 : List String := ["אמר", "מר", "ואין", "אשה", "וגר", "קונין", "עבד", "עברי", "נימא", "דלא", "כרבן", "שמעון", "בן", "גמליאל", "דתניא", "אשה", "קונה", "את", "השפחות", "ואינה", "קונה", "את", "העבדים", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אף", "קונה", "את", "העבדים", "אפילו", "תימא", "רבן", "שמעון", "בן", "גמליאל", "ולא", "קשיא", "כאן", "בעבד", "עברי", "כאן", "בעבד", "כנעני"]
def paragraph16 : List String := ["עבד", "עברי", "צניע", "לה", "עבד", "כנעני", "פריץ", "לה"]

def words : List String := paragraph15 ++ paragraph16
def permitted (broad hebrew : Bool) := broad && !hebrew

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 23).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 28).take 4 = ["אף", "קונה", "את", "העבדים"] ∧
     (words.drop 40).take 6 = ["כאן", "בעבד", "עברי", "כאן", "בעבד", "כנעני"]) ∧
    (permitted true h ≠ permitted false h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 2).take 6 = ["ואין", "אשה", "וגר", "קונין", "עבד", "עברי"] ∧
     (words.drop 32).take 6 = ["אפילו", "תימא", "רבן", "שמעון", "בן", "גמליאל"] ∧
     (words.drop 46).take 4 = ["עבד", "עברי", "צניע", "לה"]) ∧
    ((permitted b true = false ∧ permitted b false = false) ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GamlielAndTheTwoScopesOfPurchase
