import VerifiedTalmud.Catalog
/-! 126b:13–14. The first flag marks a firstborn and the second one who was a tumtum at birth and was later found to be male. Rabbi Ami reads “vehaya” as requiring a son from the moment of his coming into being, so the double portion goes only to a firstborn who was not a tumtum. Rav Naḥman bar Yitzḥak applies the same reading of “yihyeh” to the stubborn and rebellious son. The first flag marks a son otherwise liable; one who was a tumtum at birth is never liable. -/
namespace Talmud.TumtumFoundMaleFromBirth
open Catalog

def paragraph13 : List String := ["אמר", "ר'", "אמי", "טומטום", "שנקרע", "ונמצא", "זכר", "אינו", "נוטל", "פי", "שנים", "דאמר", "קרא", "(דברים", "כא,", "טו)", "והיה", "הבן", "הבכור", "לשניאה", "עד", "שיהא", "בן", "משעת", "הויה"]
def paragraph14 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "אף", "אינו", "נידון", "כבן", "סורר", "ומורה", "דאמר", "קרא", "(דברים", "כא,", "יח)", "כי", "יהיה", "לאיש", "בן", "סורר", "ומורה", "עד", "שיהא", "בן", "משעת", "הויה"]

def words : List String := paragraph13 ++ paragraph14
abbrev doublePortion (firstborn tumtumAtBirth : Bool) := firstborn && !tumtumAtBirth
abbrev rebelliousSonCase (eligible tumtumAtBirth : Bool) := eligible && !tumtumAtBirth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 3 = ["אמר", "ר'", "אמי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 25).take 5 = ["רב", "נחמן", "בר", "יצחק", "אמר"]) else
  false

theorem textualCase (f t : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 3).take 8 = ["טומטום", "שנקרע", "ונמצא", "זכר", "אינו", "נוטל", "פי", "שנים"]) ∧
    (doublePortion f t = true ↔ f = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 30).take 6 = ["אף", "אינו", "נידון", "כבן", "סורר", "ומורה"]) ∧
    (rebelliousSonCase e true = false ∧ rebelliousSonCase e false = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TumtumFoundMaleFromBirth
