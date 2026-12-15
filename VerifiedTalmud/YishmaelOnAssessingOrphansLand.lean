import VerifiedTalmud.Catalog
/-! 50a:11. The numbers represent the quality of each party’s best land. For an ordinary debtor the enactment changes the benchmark from the injured party’s land to the liable party’s. Their assessment retains the Torah benchmark even after enactment. With unequal qualities this differs from the ordinary debtor’s assessment. -/
namespace Talmud.YishmaelOnAssessingOrphansLand
open Catalog

def words : List String := ["ורבי", "ישמעאל", "היא", "דאמר", "מדאורייתא", "בדניזק", "שיימינן", "ומפני", "תיקון", "העולם", "תקינו", "רבנן", "בדמזיק", "וגבי", "יתמי", "אוקמוה", "רבנן", "אדאורייתא"]

abbrev benchmark (enactment orphans : Bool) (injured liable : Nat) := if enactment && !orphans then liable else injured

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 2 = ["ורבי", "ישמעאל"]) else
  false

theorem textualCase (i l : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 3 = ["מדאורייתא", "בדניזק", "שיימינן"] ∧
     (words.drop 10).take 3 = ["תקינו", "רבנן", "בדמזיק"]) ∧
    (benchmark false false i l = i ∧ benchmark true false i l = l) := by
  refine ⟨by decide, ?_⟩
  simp [benchmark]

theorem consequence (i l : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 5 = ["וגבי", "יתמי", "אוקמוה", "רבנן", "אדאורייתא"]) ∧
    (benchmark true true i l = i ∧ (benchmark true true i l ≠ benchmark true false i l ↔ i ≠ l)) := by
  refine ⟨by decide, ?_⟩
  simp [benchmark]

end Talmud.YishmaelOnAssessingOrphansLand
