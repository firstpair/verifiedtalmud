import VerifiedTalmud.Catalog
/-! 62a:4–5. In the explanation for Rabbi Ḥanina ben Gamliel, distinguish the proposed sufficiency of a single sprinkling from the requirement of both. Consider only the two stated dates. Hold the third day fixed while varying the seventh. This models only the discussed schedule. -/
namespace Talmud.PurificationBothDates
open Catalog

def paragraph4 : List String := ["בשלמא", "לרבי", "מאיר", "היינו", "דכתיב", "(במדבר", "יט,", "יב)", "הוא", "יתחטא", "בו", "ביום", "השלישי", "וביום", "השביעי", "יטהר", "ואם", "לא", "יתחטא", "וגו'", "אלא", "לרבי", "חנינא", "ב\"ג", "למה", "לי"]
def paragraph5 : List String := ["אצטריך", "סד\"א", "מצות", "הזאה", "בשלישי", "ובשביעי", "והיכא", "דעבד", "בחד", "מינייהו", "עבד", "קמ\"ל"]

def words : List String := paragraph4 ++ paragraph5
abbrev sufficient (third seventh : Bool) := third && seventh

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["מאיר"]) else
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 22).take 1 = ["חנינא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 11).take 5 = ["ביום", "השלישי", "וביום", "השביעי", "יטהר"] ∧
     (words.drop 32).take 6 = ["והיכא", "דעבד", "בחד", "מינייהו", "עבד", "קמ\"ל"]) ∧
    ((a || b) ≠ sufficient a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (third : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 28).take 4 = ["מצות", "הזאה", "בשלישי", "ובשביעי"]) ∧
    (sufficient third true ≠ sufficient third false ↔ third = true) := by
  refine ⟨by decide, ?_⟩
  cases third <;> decide

end Talmud.PurificationBothDates
