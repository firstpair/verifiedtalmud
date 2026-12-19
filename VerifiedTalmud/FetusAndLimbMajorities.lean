import VerifiedTalmud.Catalog
/-! 70a:10–12. Rava asks about treating a limb by its majority. If the emerging half includes most of a limb with some part still inside, crediting that remainder would make a strict majority. The suggestion is not decided by this computation. Use ten equal units, six outside including two of a five-unit limb. Disregarding those two units would erase a real majority. The reply keeps the whole-fetus measurement here. -/
namespace Talmud.FetusAndLimbMajorities
open Catalog

def paragraph10 : List String := ["ת\"ש", "יצא", "רובו", "הרי", "זה", "יקבר", "מאי", "רובו", "אילימא", "רובו", "ממש", "עד", "השתא", "לא", "אשמעינן", "דרובו", "ככולו"]
def paragraph11 : List String := ["אלא", "לאו", "כגון", "שיצא", "חציו", "ברוב", "אבר"]
def paragraph12 : List String := ["לא", "כגון", "שיצא", "רובו", "במיעוט", "אבר", "וקמ\"ל", "דלא", "שבקינן", "רובו", "דעובר", "דבהמה", "ואזלינן", "בתר", "אבר"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
def context70ap6 : List String := ["בעי", "רבא", "הלכו", "באיברין", "אחר", "הרוב", "או", "לא", "הלכו", "באיברין", "אחר", "הרוב"]
def whole (out total : Nat) := total < 2*out
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context70ap6.drop 0).take 2 = ["בעי", "רבא"]) else
  false

theorem textualCase (half rest : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 5 = ["יצא", "רובו", "הרי", "זה", "יקבר"] ∧
     (words.drop 15).take 2 = ["דרובו", "ככולו"] ∧
     (words.drop 20).take 4 = ["שיצא", "חציו", "ברוב", "אבר"]) ∧
    (0 < rest → ¬ whole half (2*half) ∧ whole (half+rest) (2*half)) := by
  refine ⟨by decide, ?_⟩
  unfold whole
  omega

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 26).take 4 = ["שיצא", "רובו", "במיעוט", "אבר"] ∧
     (words.drop 31).take 8 = ["דלא", "שבקינן", "רובו", "דעובר", "דבהמה", "ואזלינן", "בתר", "אבר"]) ∧
    (whole 6 10 ∧ ¬whole 2 5 ∧ ¬whole (6-2) 10) := by
  refine ⟨by decide, ?_⟩
  unfold whole
  decide

end Talmud.FetusAndLimbMajorities
