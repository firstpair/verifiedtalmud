import VerifiedTalmud.Catalog
/-! 18b:10–12. The first flag marks an offspring or substitute of a thanks offering, the second the animal he chooses to offer; offspring and substitutes are offered as thanks offerings without bread. Whichever of the two he chooses is offered with its bread: “he shall offer it”. -/
namespace Talmud.OffspringOfThanksOfferingWithoutBread
open Catalog

def paragraph10 : List String := ["מתני׳", "ולד", "תודה", "ותמורתה", "ולדן", "ולד", "ולדן", "עד", "סוף", "כל", "הדורות", "הרי", "אלו", "כתודה", "ובלבד", "שאין", "טעונין", "לחם:"]
def paragraph11 : List String := ["גמ׳", "מנא", "הני", "מילי", "דת\"ר", "מהו", "אומר", "(ויקרא", "ז,", "יב)", "יקריבנו"]
def paragraph12 : List String := ["מפריש", "תודה", "ואבדה", "והפריש", "אחרת", "תחתיה", "ונמצאת", "הראשונה", "והרי", "שתיהן", "עומדות", "מנין", "שאיזו", "שירצה", "יקריב", "ולחמה", "עמה", "ת\"ל", "תודה", "יקריב"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev needsBread (offspringOrSubstitute chosen : Bool) : Bool := !offspringOrSubstitute && chosen

theorem textualCase  :
    ((words.drop 11).take 6 = ["הרי", "אלו", "כתודה", "ובלבד", "שאין", "טעונין"]) ∧
    (needsBread true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 5 = ["ונמצאת", "הראשונה", "והרי", "שתיהן", "עומדות"]) ∧
    (needsBread false true = true ∧ needsBread false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OffspringOfThanksOfferingWithoutBread
