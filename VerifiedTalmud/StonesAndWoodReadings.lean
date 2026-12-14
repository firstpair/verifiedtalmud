import VerifiedTalmud.Catalog
/-! 100b:14. A true flag denotes the clause about quarrying stones and a false flag the clause about splitting wood. The reading has two groups, one for each clause. Rava’s reading reverses the preceding one. -/
namespace Talmud.StonesAndWoodReadings
open Catalog

def words : List String := ["רבא", "אמר", "איפכא", "והיינו", "דאמר", "רב", "משרשיא", "משמיה", "דרבא", "מאי", "דכתיב", "(קהלת", "י,", "ט)", "מסיע", "אבנים", "יעצב", "בהם", "אלו", "בעלי", "משנה", "(קהלת", "י,", "ט)", "ובוקע", "עצים", "יסכן", "בם", "אלו", "בעלי", "תלמוד"]

abbrev mishnah (stones : Bool) := stones

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 6).take 1 = ["משרשיא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 14).take 7 = ["מסיע", "אבנים", "יעצב", "בהם", "אלו", "בעלי", "משנה"]) ∧
    (mishnah s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 24).take 7 = ["ובוקע", "עצים", "יסכן", "בם", "אלו", "בעלי", "תלמוד"]) ∧
    (mishnah s ≠ mishnah (!s)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StonesAndWoodReadings
