import VerifiedTalmud.Catalog
/-! 59a:17–18. A true flag marks the blood of an offering. Other parts are the case with the flag false. The paragraph extends the concession about blood to Rav. Two items are treated alike exactly when they agree on being blood. -/
namespace Talmud.BloodConcessionParallel
open Catalog

def paragraph17 : List String := ["כדאמר", "רבא", "מודה", "היה", "ר'", "יהודה", "בדמים", "הכא", "נמי", "מודה", "רב", "בדמים"]
def paragraph18 : List String := ["מאי", "ר'", "יהודה", "דתניא", "(מלכים", "א", "ח,", "סד)", "ביום", "ההוא", "קידש", "המלך", "תוך", "החצר", "וגו'", "כי", "מזבח", "(שעשה", "משה)", "קטן", "מהכיל", "דברים", "ככתבן", "דברי", "רבי", "יהודה"]

def words : List String := paragraph17 ++ paragraph18
abbrev floorServes (blood : Bool) := !blood

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 9).take 2 = ["מודה", "רב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 5 = ["מודה", "היה", "ר'", "יהודה", "בדמים"]) ∧
    (floorServes b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 5 = ["הכא", "נמי", "מודה", "רב", "בדמים"]) ∧
    (floorServes a = floorServes b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BloodConcessionParallel
