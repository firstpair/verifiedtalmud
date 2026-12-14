import VerifiedTalmud.Catalog
/-! 22b:16. The flags mark falling on the face, on the knees, and spreading hands and feet; the number names the kind (1 kidda, 2 keria, 3 prostration). Kidda is on the face, as Bathsheba bowed with her face to the ground. Prostration is spreading hands and feet, as Joseph’s dream says; whenever the limbs are spread the kind is prostration whatever else. -/
namespace Talmud.KiddaKeriaAndProstration
open Catalog

def words : List String := ["תנו", "רבנן", "קידה", "על", "אפים", "שנאמר", "(מלכים", "א", "א,", "לא)", "ותקד", "בת", "שבע", "אפים", "ארץ", "כריעה", "על", "ברכים", "וכן", "הוא", "אומר", "(מלכים", "א", "ח,", "נד)", "מכרוע", "על", "ברכיו", "השתחואה", "זו", "פישוט", "ידים", "ורגלים", "שנאמר", "(בראשית", "לז,", "י)", "הבוא", "נבוא", "אני", "ואמך", "ואחיך", "להשתחות", "לך", "ארצה"]

abbrev bowKind (onFace onKnees limbsSpread : Bool) : Nat := if limbsSpread then 3 else if onKnees then 2 else if onFace then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «batsheva3» then decide ((words.drop 10).take 3 = ["ותקד", "בת", "שבע"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «batsheva3» = true ∧
     (words.drop 2).take 3 = ["קידה", "על", "אפים"]) ∧
    (bowKind true false false = 1 ∧ bowKind f true false = 2) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f k : Bool) :
    (inPassage «batsheva3» = true ∧
     (words.drop 28).take 5 = ["השתחואה", "זו", "פישוט", "ידים", "ורגלים"]) ∧
    (bowKind f k true = 3) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases k <;> decide

end Talmud.KiddaKeriaAndProstration
