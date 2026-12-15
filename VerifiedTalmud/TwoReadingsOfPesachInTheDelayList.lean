import VerifiedTalmud.Catalog
/-! 5a:6–9. For Rav Ḥisda it supplies no applicable case. For Rav Sheshet it denotes an animal now brought as a peace offering. In this pair the first component records Paschal origin and the second records applicability to a peace offering. -/
namespace Talmud.TwoReadingsOfPesachInTheDelayList
open Catalog

def paragraph6 : List String := ["ופסח", "בר", "מיקרב", "ברגלים", "הוא", "פסח", "זימנא", "קביעא", "ליה", "אי", "אקרביה", "אקרביה", "ואי", "לא", "אקרביה", "אידחי", "ליה"]
def paragraph7 : List String := ["אמר", "רב", "חסדא", "פסח", "כדי", "נסבה"]
def paragraph8 : List String := ["רב", "ששת", "אמר", "מאי", "פסח", "שלמי", "פסח"]
def paragraph9 : List String := ["אי", "הכי", "היינו", "שלמים", "תנא", "שלמים", "הבאין", "מחמת", "פסח", "ותנא", "שלמים", "הבאין", "מחמת", "עצמן", "סלקא", "דעתך", "אמינא", "הואיל", "ומחמת", "פסח", "קאתו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev subjectToDelay (peaceOffering : Bool) := peaceOffering
abbrev contributesCase (sheshet : Bool) := sheshet && subjectToDelay true

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 18).take 2 = ["רב", "חסדא"]) else
  if p = «rav-sheshet» then decide ((words.drop 23).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 5).take 4 = ["פסח", "זימנא", "קביעא", "ליה"] ∧
     (words.drop 17).take 6 = ["אמר", "רב", "חסדא", "פסח", "כדי", "נסבה"] ∧
     (words.drop 23).take 7 = ["רב", "ששת", "אמר", "מאי", "פסח", "שלמי", "פסח"]) ∧
    (subjectToDelay false = false ∧ contributesCase false = false ∧ contributesCase true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 34).take 10 = ["תנא", "שלמים", "הבאין", "מחמת", "פסח", "ותנא", "שלמים", "הבאין", "מחמת", "עצמן"]) ∧
    ((true,subjectToDelay true) ≠ (false,subjectToDelay true) ∧ (true,subjectToDelay true).2 = (false,subjectToDelay true).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfPesachInTheDelayList
