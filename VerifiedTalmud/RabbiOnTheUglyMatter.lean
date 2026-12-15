import VerifiedTalmud.Catalog
/-! 24b:16. The flags mark that the matter is ugly and that the ruling follows Rabbi. Rabbi rules that since the matter is ugly she must leave even without witnesses to adultery. The flags mark that a peddler is seen leaving and that the woman is girding her apron. Only both together make the matter ugly, and then on Rabbi’s view she leaves. -/
namespace Talmud.RabbiOnTheUglyMatter
open Catalog

def words : List String := ["ואי", "בעית", "אימא", "הני", "מתנייתא", "רבי", "היא", "דתניא", "רוכל", "יוצא", "ואשה", "חוגרת", "בסינר", "אמר", "רבי", "הואיל", "ומכוער", "הדבר", "תצא", "רוק", "למעלה", "מן", "הכילה", "אמר", "רבי", "הואיל", "ומכוער", "הדבר", "תצא"]

abbrev suspicious (peddlerLeaves womanGirding : Bool) : Bool := peddlerLeaves && womanGirding
abbrev mustLeave (ugly rabbiView : Bool) : Bool := ugly && rabbiView

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 13).take 2 = ["אמר", "רבי"]) else
  false

theorem textualCase (u r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 15).take 4 = ["הואיל", "ומכוער", "הדבר", "תצא"]) ∧
    (mustLeave u r = true ↔ u = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases r <;> decide

theorem consequence (p w : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 5 = ["רוכל", "יוצא", "ואשה", "חוגרת", "בסינר"]) ∧
    (mustLeave (suspicious p w) true = true ↔ p = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

end Talmud.RabbiOnTheUglyMatter
