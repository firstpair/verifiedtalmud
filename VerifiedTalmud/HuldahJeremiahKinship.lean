import VerifiedTalmud.Catalog
/-! 14b:5. Record only the relation stated in the answer. The degree of kinship is not specified here. The question concerns Huldah prophesying where Jeremiah was active. The model stores the relation in the direction the answer states it. -/
namespace Talmud.HuldahJeremiahKinship
open Catalog

def words : List String := ["חולדה", "דכתיב", "(מלכים", "ב", "כב,", "יד)", "וילך", "חלקיהו", "הכהן", "ואחיקם", "ועכבור", "וגו'", "ובמקום", "דקאי", "ירמיה", "היכי", "מתנביא", "איהי", "אמרי", "בי", "רב", "משמיה", "דרב", "חולדה", "קרובת", "ירמיה", "היתה", "ולא", "הוה", "מקפיד", "עליה"]

abbrev kin (p : Person) : Option Person := if p = «huldah» then some «jeremiah» else none

def inPassage (p : Person) : Bool :=
  if p = «huldah» then decide ((words.drop 0).take 1 = ["חולדה"]) else
  if p = «jeremiah» then decide ((words.drop 14).take 1 = ["ירמיה"]) else
  if p = «rav» then decide ((words.drop 21).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase  :
    (inPassage «huldah» = true ∧
     inPassage «jeremiah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 4 = ["חולדה", "קרובת", "ירמיה", "היתה"]) ∧
    (kin «huldah» = some «jeremiah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «huldah» = true ∧
     inPassage «jeremiah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 6 = ["ובמקום", "דקאי", "ירמיה", "היכי", "מתנביא", "איהי"] ∧
     (words.drop 27).take 4 = ["ולא", "הוה", "מקפיד", "עליה"]) ∧
    (kin «jeremiah» = none ∧ kin «huldah» ≠ kin «jeremiah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HuldahJeremiahKinship
