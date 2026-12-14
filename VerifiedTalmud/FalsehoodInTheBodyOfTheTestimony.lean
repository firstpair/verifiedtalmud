import VerifiedTalmud.Catalog
/-! 5a:8–9. Only when the falsehood lies in their own persons (“you were with us elsewhere”), whatever is said about the event; flags: the alibi claim and a direct denial. Rav Adda is left unnamed. The same: a mere contradiction of the event, without the alibi, does not make them conspiring witnesses. -/
namespace Talmud.FalsehoodInTheBodyOfTheTestimony
open Catalog

def paragraph8 : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "רב", "אדא", "דאמר", "קרא", "(דברים", "יט,", "יח)", "והנה", "עד", "שקר", "העד", "שקר", "ענה", "עד", "שתשקר", "גופה", "של", "עדות"]
def paragraph9 : List String := ["דבי", "ר'", "ישמעאל", "תנא", "(דברים", "יט,", "טז)", "לענות", "בו", "סרה", "עד", "שתסרה", "גופה", "של", "עדות"]

def words : List String := paragraph8 ++ paragraph9
abbrev conspiring (elsewhereClaim directDenial : Bool) : Bool := elsewhereClaim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 25).take 2 = ["ישמעאל", "תנא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 18).take 5 = ["עד", "שתשקר", "גופה", "של", "עדות"]) ∧
    (conspiring true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 32).take 6 = ["סרה", "עד", "שתסרה", "גופה", "של", "עדות"]) ∧
    (conspiring false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FalsehoodInTheBodyOfTheTestimony
