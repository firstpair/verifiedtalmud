import VerifiedTalmud.Catalog
/-! 26b:2–3. The flags mark that he rent at a mended seam and that the mending was Alexandrian. Rav Ḥisda: rending at a seam counts only when it was Alexandrian mending. The flags mark his view and that the garment was turned upside down. The first tanna lets one turn it and mend; Rabbi Shimon ben Elazar forbids the mending. -/
namespace Talmud.MendingARentGarment
open Catalog

def paragraph2 : List String := ["ת\"ר", "הקורע", "מתוך", "השלל", "מתוך", "המלל", "מתוך", "הלקט", "מתוך", "הסולמות", "לא", "יצא", "מתוך", "האיחוי", "יצא", "אמר", "רב", "חסדא", "ובאיחוי", "אלכסנדרי"]
def paragraph3 : List String := ["ת\"ר", "רשאי", "להופכו", "למטה", "ולאחותו", "ר'", "שמעון", "בן", "אלעזר", "אוסר", "לאחותו", "וכשם", "שהמוכר", "אסור", "לאחותו", "כך", "הלוקח", "אסור", "לאחותו", "ולפיכך", "מוכר", "צריך", "להודיעו", "ללוקח"]

def words : List String := paragraph2 ++ paragraph3
abbrev rendValid (fromMend alexandrian : Bool) : Bool := !fromMend || alexandrian
abbrev mayMend (rsbeView turnedDown : Bool) : Bool := !rsbeView && turnedDown

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 16).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 26).take 3 = ["שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 15).take 5 = ["אמר", "רב", "חסדא", "ובאיחוי", "אלכסנדרי"]) ∧
    (rendValid true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 25).take 6 = ["ר'", "שמעון", "בן", "אלעזר", "אוסר", "לאחותו"]) ∧
    (mayMend true t = false ∧ (mayMend false t = t)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MendingARentGarment
