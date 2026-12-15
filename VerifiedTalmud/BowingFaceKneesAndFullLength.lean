import VerifiedTalmud.Catalog
/-! 16b:9. Kind 1 is kidda, 2 keria, 3 prostration; part 1 is the face, 2 the knees, 3 the spread hands and feet. Kidda is on the face, as Bathsheba bowed with her face to the ground; keria is on the knees. Prostration is spreading the hands and feet, not merely the face or knees. -/
namespace Talmud.BowingFaceKneesAndFullLength
open Catalog

def words : List String := ["ת\"ר", "קידה", "על", "אפים", "וכן", "הוא", "אומר", "(מלכים", "א", "א,", "לא)", "ותקד", "בת", "שבע", "אפים", "ארץ", "כריעה", "על", "ברכים", "וכן", "הוא", "אומר", "(מלכים", "א", "ח,", "נד)", "מכרוע", "על", "ברכיו", "השתחואה", "זו", "פישוט", "ידים", "ורגלים", "וכן", "אומר", "(בראשית", "לז,", "י)", "הבוא", "נבוא", "אני", "ואמך", "ואחיך", "להשתחות", "לך", "ארצה:"]

abbrev touches (kind part : Nat) : Bool := decide (kind = part)

def inPassage (p : Person) : Bool :=
  if p = «batsheva3» then decide ((words.drop 12).take 2 = ["בת", "שבע"]) else
  false

theorem textualCase  :
    (inPassage «batsheva3» = true ∧
     (words.drop 11).take 5 = ["ותקד", "בת", "שבע", "אפים", "ארץ"]) ∧
    (touches 1 1 = true ∧ touches 2 2 = true ∧ touches 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «batsheva3» = true ∧
     (words.drop 29).take 5 = ["השתחואה", "זו", "פישוט", "ידים", "ורגלים"]) ∧
    (touches 3 3 = true ∧ touches 3 1 = false ∧ touches 3 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BowingFaceKneesAndFullLength
