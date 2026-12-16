import VerifiedTalmud.Catalog
/-! 73a:10. Represent the thread of sand by a boundary position. The reply limits even a larger advance. The same boundary constrains both waves in the narrated exchange. -/
namespace Talmud.TheWavesAndTheSandBoundary
open Catalog

def words : List String := ["ורמי", "לה", "גלא", "קלא", "לחברתה", "חבירתי", "שבקת", "מידי", "בעלמא", "דלא", "שטפתיה", "דניתי", "אנא", "ונאבדיה", "א\"ל", "פוק", "חזי", "גבורתא", "דמריך", "מלא", "חוטא", "חלא", "ולא", "עברי", "שנאמר", "(ירמיהו", "ה,", "כב)", "האותי", "לא", "תיראו", "נאם", "ה'", "אם", "מפני", "לא", "תחילו", "אשר", "שמתי", "חול", "גבול", "לים", "חוק", "עולם", "ולא", "יעברנהו"]

abbrev reach376 (attempt limit : Nat) := min attempt limit

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 25).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase (b d : Nat) :
    (inPassage «jeremiah» = true ∧
     (words.drop 19).take 5 = ["מלא", "חוטא", "חלא", "ולא", "עברי"]) ∧
    (reach376 (b+d) b = b) := by
  refine ⟨by decide, ?_⟩
  unfold reach376; omega

theorem consequence (x y b : Nat) :
    (inPassage «jeremiah» = true ∧
     (words.drop 37).take 9 = ["אשר", "שמתי", "חול", "גבול", "לים", "חוק", "עולם", "ולא", "יעברנהו"]) ∧
    (max (reach376 x b) (reach376 y b) ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold reach376; omega

end Talmud.TheWavesAndTheSandBoundary
