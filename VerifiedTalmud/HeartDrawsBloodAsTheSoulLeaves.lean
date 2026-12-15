import VerifiedTalmud.Catalog
/-! 22a:9. The first flag marks the moment the animal dies, the second the heart drawing blood from elsewhere. Blood reaching the heart from outside needs explaining. When the soul departs, the heart draws blood in from elsewhere. -/
namespace Talmud.HeartDrawsBloodAsTheSoulLeaves
open Catalog

def words : List String := ["מעלמא", "מהיכא", "אתי", "ליה", "א\"ר", "זירא", "בשעה", "שהנשמה", "יוצאה", "מישרף", "שריף:"]

abbrev bloodFromOutside (dying drawsIn : Bool) : Bool := dying && drawsIn

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 5).take 1 = ["זירא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 4 = ["מעלמא", "מהיכא", "אתי", "ליה"]) ∧
    (bloodFromOutside d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 6).take 5 = ["בשעה", "שהנשמה", "יוצאה", "מישרף", "שריף:"]) ∧
    (bloodFromOutside true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.HeartDrawsBloodAsTheSoulLeaves
