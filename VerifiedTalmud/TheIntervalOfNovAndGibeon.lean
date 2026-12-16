import VerifiedTalmud.Catalog
/-! 119a:3–4. Number Shiloh, Nov, Gibeon and Jerusalem in order from zero. Rest and inheritance mark the endpoints. In this reading private altars are permitted in the two intervening phases of Nov and Gibeon. -/
namespace Talmud.TheIntervalOfNovAndGibeon
open Catalog

def paragraph3 : List String := ["באו", "לנוב", "וגבעון", "[וכו']:", "מנא", "ה\"מ", "דת\"ר", "(דברים", "יב,", "ט)", "כי", "לא", "באתם", "עד", "עתה", "אל", "המנוחה", "ואל", "הנחלה"]
def paragraph4 : List String := ["אל", "המנוחה", "זו", "שילה", "נחלה", "זו", "ירושלי'", "למה", "חלקן", "כדי", "ליתן", "היתר", "בין", "זה", "לזה"]

def words : List String := paragraph3 ++ paragraph4
abbrev interval355 (phase : Nat) := 0 < phase ∧ phase < 3

theorem textualCase  :
    ((words.drop 15).take 4 = ["אל", "המנוחה", "ואל", "הנחלה"] ∧
     (words.drop 19).take 7 = ["אל", "המנוחה", "זו", "שילה", "נחלה", "זו", "ירושלי'"]) ∧
    (¬ interval355 0 ∧ ¬ interval355 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Nat) :
    ((words.drop 29).take 5 = ["ליתן", "היתר", "בין", "זה", "לזה"]) ∧
    (interval355 p ↔ p = 1 ∨ p = 2) := by
  refine ⟨by decide, ?_⟩
  unfold interval355
  omega

end Talmud.TheIntervalOfNovAndGibeon
