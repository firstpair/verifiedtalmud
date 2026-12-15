import VerifiedTalmud.Catalog
/-! 37b:10–11. Index the paired recitations from zero and reserve successive positions for each pair. Whenever two pairs occur in succession the first curse is earlier than the next blessing. -/
namespace Talmud.AlternationAtGerizimAndEbal
open Catalog

def paragraph10 : List String := ["ת\"ר", "(דברים", "יא,", "כט)", "ונתת", "את", "הברכה", "על", "הר", "גריזים", "ואת", "הקללה", "וגו", "מה", "תלמוד", "לומר", "אם", "ללמד", "שתהא", "ברכה", "על", "הר", "גריזים", "וקללה", "על", "הר", "עיבל", "הרי", "כבר", "נאמר", "(דברים", "כז,", "יב)", "אלה", "יעמדו", "לברך", "את", "העם", "על", "הר", "גריזים", "וכתיב", "(דברים", "כז,", "יג)", "ואלה", "יעמדו", "על", "הקללה", "בהר", "עיבל", "אלא", "להקדים", "ברכה", "לקללה"]
def paragraph11 : List String := ["יכול", "יהיו", "כל", "הברכות", "קודמות", "לקללות", "תלמוד", "לומר", "ברכה", "וקללה", "ברכה", "אחת", "קודמת", "לקללה", "ואין", "כל", "הברכות", "קודמות", "לקללות"]

def words : List String := paragraph10 ++ paragraph11
abbrev blessing (n : Nat) := 2*n
abbrev curse (n : Nat) := 2*n+1

theorem textualCase (n : Nat) :
    ((words.drop 51).take 4 = ["אלא", "להקדים", "ברכה", "לקללה"]) ∧
    (blessing n + 1 = curse n) := by
  refine ⟨by decide, ?_⟩
  unfold blessing curse
  omega

theorem consequence (n : Nat) :
    ((words.drop 65).take 9 = ["ברכה", "אחת", "קודמת", "לקללה", "ואין", "כל", "הברכות", "קודמות", "לקללות"]) ∧
    (curse n + 1 = blessing (n+1) ∧ curse n < blessing (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold blessing curse
  omega

end Talmud.AlternationAtGerizimAndEbal
