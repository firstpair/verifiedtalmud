import VerifiedTalmud.Catalog
/-! 34b:3. Kidda on the face, as Bathsheba bowed; keria on the knees; hishtaḥava’a with limbs spread: three. Bowing with hands and legs spread, as in “shall we bow down to you to the ground”. Jacob and Joseph appear only in the English. -/
namespace Talmud.ThreeKindsOfBowing
open Catalog

def words : List String := ["ת\"ר", "קידה", "על", "אפים", "שנאמר", "(מלכים", "א", "א,", "לא)", "ותקד", "בת", "שבע", "אפים", "ארץ", "כריעה", "על", "ברכים", "שנאמר", "מכרוע", "על", "ברכיו", "השתחואה", "זו", "פשוט", "ידים", "ורגלים", "שנאמר", "(בראשית", "לז,", "י)", "הבא", "נבא", "אני", "ואמך", "ואחיך", "להשתחות", "לך", "ארצה"]

abbrev bowKinds (kidda keria hishtachavaa : Nat) : Nat := kidda + keria + hishtachavaa
abbrev fullProstration (handsSpread legsSpread : Bool) : Bool := handsSpread && legsSpread

def inPassage (p : Person) : Bool :=
  if p = «batsheva3» then decide ((words.drop 9).take 3 = ["ותקד", "בת", "שבע"]) else
  false

theorem textualCase  :
    (inPassage «batsheva3» = true ∧
     (words.drop 1).take 4 = ["קידה", "על", "אפים", "שנאמר"]) ∧
    (bowKinds 1 1 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «batsheva3» = true ∧
     (words.drop 21).take 5 = ["השתחואה", "זו", "פשוט", "ידים", "ורגלים"]) ∧
    (fullProstration true true = true ∧ fullProstration h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ThreeKindsOfBowing
