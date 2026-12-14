import VerifiedTalmud.Catalog
/-! 54b:9. The first flag marks tithing new and old flocks together, the second tithing two species together. The juxtaposition of year by year forbade only mixing years. Rava retracted, so he now forbids mixing species as well; or the other statement is Rav Pappa’s. The two rules differ only for two species of the same year. -/
namespace Talmud.YearByYearRetracted
open Catalog

def words : List String := ["והא", "רבא", "הוא", "דאמר", "שנה", "לשנה", "הקשתיו", "ולא", "לדבר", "אחר", "הדר", "ביה", "רבא", "מההיא", "ואיבעית", "אימא", "חדא", "מיניה", "רב", "פפא", "אמרה:"]

abbrev forbiddenEarlier (newAndOld twoSpecies : Bool) : Bool := newAndOld
abbrev forbiddenLater (newAndOld twoSpecies : Bool) : Bool := newAndOld || twoSpecies

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["והא", "רבא", "הוא"]) else
  if p = «rav-pappa» then decide ((words.drop 17).take 3 = ["מיניה", "רב", "פפא"]) else
  false

theorem textualCase (n s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 4).take 6 = ["שנה", "לשנה", "הקשתיו", "ולא", "לדבר", "אחר"]) ∧
    (forbiddenEarlier false true = false ∧ (forbiddenEarlier n s = true ↔ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

theorem consequence (n s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 10).take 4 = ["הדר", "ביה", "רבא", "מההיא"]) ∧
    ((forbiddenLater n s = true ↔ n = true ∨ s = true) ∧ (forbiddenEarlier n s = forbiddenLater n s ↔ n = true ∨ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

end Talmud.YearByYearRetracted
