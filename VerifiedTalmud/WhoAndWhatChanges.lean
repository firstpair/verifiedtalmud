import VerifiedTalmud.Catalog
/-! 18a:13, 18a:14. Test only the oil case raised later. The inclusive rule covers all three positions. The suggested exclusion would omit the two offices treated there as anointed. Represent a change in the designated relation by unequal endpoints. Both illustrations concern a departure from a prior commitment. Returning to the original destination after an intermediate change still involves a departure on each leg. This abstracts from liability. -/
namespace Talmud.WhoAndWhatChanges
open Catalog

def paragraph13 : List String := ["ת\"ר", "(ויקרא", "ה", "טו)", "נפש", "אחד", "היחיד", "ואחד", "הנשיא", "ואחד", "המשיח"]
def paragraph14 : List String := ["(ויקרא", "ה,", "טו)", "כי", "תמעל", "מעל", "אין", "מעל", "אלא", "שנוי", "וכן", "הוא", "אומר", "(במדבר", "ה,", "יב)", "איש", "איש", "כי", "תשטה", "אשתו", "ומעלה", "בו", "מעל", "ואומר", "(דברי", "הימים", "א", "ה,", "כה)", "וימעלו", "באלהי"]
def context18bp1 : List String := ["אבותיהם", "ויזנו", "אחרי", "הבעלים"]
def context19ap5 : List String := ["מהו", "דתימא", "אמר", "רחמנא", "(שמות", "ל,", "לג)", "ואשר", "יתן", "ממנו", "על", "זר", "והאי", "לאו", "זר", "הוא", "דהא", "אימשח", "בגוויה", "קמ\"ל"]
def words : List String := paragraph13 ++ paragraph14

inductive Actor where
  | individual | ruler | anointed
  deriving DecidableEq
def included (a : Actor) (excludeAnointed : Bool) :=
  !excludeAnointed || (a == .individual)
def changed (fromPurpose toPurpose : Nat) := fromPurpose ≠ toPurpose

theorem allThree (x : Actor) :
    ((context19ap5.drop 16).take 4 = ["דהא", "אימשח", "בגוויה", "קמ\"ל"] ∧
     (words.drop 4).take 7 = ["נפש", "אחד", "היחיד", "ואחד", "הנשיא", "ואחד", "המשיח"]) ∧
    (included x false = true ∧ (included x true = false ↔ x = .ruler ∨ x = .anointed)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem diversion (a b : Nat) :
    ((context18bp1.drop 0).take 4 = ["אבותיהם", "ויזנו", "אחרי", "הבעלים"] ∧
     (words.drop 17).take 4 = ["אין", "מעל", "אלא", "שנוי"] ∧
     (words.drop 32).take 3 = ["ומעלה", "בו", "מעל"] ∧
     (words.drop 41).take 2 = ["וימעלו", "באלהי"]) ∧
    (changed a b → changed b a ∧ ¬ changed a a) := by
  refine ⟨by decide, ?_⟩
  unfold changed
  omega

end Talmud.WhoAndWhatChanges
