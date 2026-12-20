import VerifiedTalmud.Catalog
/-! 20a:15. Assume each act makes a qualifying bald spot. Under the successive reading the count reaches the number of acts exactly when there are at least as many warnings. One warning covers one sequential occasion. Applying the substance with all five fingertips in the same instant lets that warning address every distinct spot. Compute the gain for any positive number of simultaneous acts. -/
namespace Talmud.FiveFingertipsAndOneWarning
open Catalog

def words : List String := ["הני", "ד'", "וה'", "קריחות", "ה\"ד", "אילימא", "בזה", "אחר", "זה", "ובחמש", "התראות", "פשיטא"]
def context20ap14 : List String := ["נאמר", "כאן", "קרחה", "ונאמר", "להלן", "קרחה", "מה", "להלן", "חייב", "על", "כל", "קרחה", "וקרחה", "וחייב", "על", "הראש", "כבין", "העינים", "אף", "כאן", "חייב", "על", "כל", "קרחה", "וקרחה", "וחייב", "על", "הראש", "כבין", "העינים", "ומה", "להלן", "על", "מת", "אף", "כאן", "על", "מת"]
def context20bp1 : List String := ["אלא", "בחדא", "התראה", "מי", "מחייב", "והתנן", "נזיר", "שהיה", "שותה", "יין", "כל", "היום", "אינו", "חייב", "אלא", "אחת", "אמרו", "לו", "אל", "תשתה", "אל", "תשתה", "והוא", "שותה", "חייב", "על", "כל", "אחת", "ואחת", "לא", "צריכא", "דסך", "חמש", "אצבעותיו", "נשא", "ואותבינהו", "בבת", "אחת", "דהויא", "ליה", "התראה", "לכל", "חדא", "וחדא"]


def covered (acts warnings : Nat) (simultaneous : Bool) :=
  if simultaneous && decide (0 < warnings) then acts else min acts warnings

theorem separate (n w : Nat) :
    ((context20ap14.drop 8).take 5 = ["חייב", "על", "כל", "קרחה", "וקרחה"] ∧
     (words.drop 0).take 5 = ["הני", "ד'", "וה'", "קריחות", "ה\"ד"] ∧
     (words.drop 5).take 7 = ["אילימא", "בזה", "אחר", "זה", "ובחמש", "התראות", "פשיטא"]) ∧
    (covered n w false = n ↔ n ≤ w) := by
  refine ⟨by decide, ?_⟩
  simp [covered] <;> omega

theorem simultaneous (n : Nat) :
    ((context20bp1.drop 6).take 10 = ["נזיר", "שהיה", "שותה", "יין", "כל", "היום", "אינו", "חייב", "אלא", "אחת"] ∧
     (context20bp1.drop 31).take 7 = ["דסך", "חמש", "אצבעותיו", "נשא", "ואותבינהו", "בבת", "אחת"] ∧
     (context20bp1.drop 38).take 6 = ["דהויא", "ליה", "התראה", "לכל", "חדא", "וחדא"] ∧
     (words.drop 6).take 5 = ["בזה", "אחר", "זה", "ובחמש", "התראות"]) ∧
    (covered (n+1) 1 true = covered (n+1) 1 false + n) := by
  refine ⟨by decide, ?_⟩
  simp [covered] <;> omega

end Talmud.FiveFingertipsAndOneWarning
