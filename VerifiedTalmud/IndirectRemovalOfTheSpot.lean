import VerifiedTalmud.Catalog
/-! 133a:4. The first flag marks an act done on the spot itself; the second marks an ordinary use such as a tie on the foot or a pole on the shoulder. Some attach the dispute of Abaye and Rava to this baraita. The act is an ordinary one and is not done on the spot. -/
namespace Talmud.IndirectRemovalOfTheSpot
open Catalog

def words : List String := ["איכא", "דמתני", "להא", "דאביי", "ורבא", "אהא", "(דברים", "כד,", "ח)", "השמר", "בנגע", "הצרעת", "לשמור", "מאד", "ולעשות", "לעשות", "אי", "אתה", "עושה", "אבל", "עושה", "אתה", "בסיב", "שעל", "גבי", "רגלו", "ובמוט", "שעל", "גבי", "כתיפו", "ואם", "עברה", "עברה"]

abbrev allowed (direct ordinaryUse : Bool) : Bool := !direct && ordinaryUse

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 2 = ["להא", "דאביי"]) else
  if p = «rava» then decide ((words.drop 4).take 2 = ["ורבא", "אהא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 4 = ["לעשות", "אי", "אתה", "עושה"]) ∧
    (allowed true u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 11 = ["בסיב", "שעל", "גבי", "רגלו", "ובמוט", "שעל", "גבי", "כתיפו", "ואם", "עברה", "עברה"]) ∧
    (allowed false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IndirectRemovalOfTheSpot
