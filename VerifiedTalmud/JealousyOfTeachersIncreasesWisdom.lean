import VerifiedTalmud.Catalog
/-! 21a:11. The first flag marks a teacher who knows he has no rival, the second Rav Dimi’s view. Rava fears that such a teacher grows negligent. The dismissed teacher keeps trying to be rehired, and jealousy among teachers increases wisdom, so even the sole teacher stays diligent. -/
namespace Talmud.JealousyOfTeachersIncreasesWisdom
open Catalog

def words : List String := ["ואמר", "רבא", "האי", "מקרי", "ינוקי", "דגריס", "ואיכא", "אחרינא", "דגריס", "טפי", "מיניה", "לא", "מסלקינן", "ליה", "דלמא", "אתי", "לאיתרשולי", "רב", "דימי", "מנהרדעא", "אמר", "כ\"ש", "דגריס", "טפי", "קנאת", "סופרים", "תרבה", "חכמה"]

abbrev negligent (soleTeacher dimi : Bool) : Bool := soleTeacher && !dimi

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ואמר", "רבא"]) else
  if p = «rav-dimi-of-nehardea» then decide ((words.drop 17).take 3 = ["רב", "דימי", "מנהרדעא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-dimi-of-nehardea» = true ∧
     (words.drop 11).take 6 = ["לא", "מסלקינן", "ליה", "דלמא", "אתי", "לאיתרשולי"]) ∧
    (negligent s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-dimi-of-nehardea» = true ∧
     (words.drop 24).take 4 = ["קנאת", "סופרים", "תרבה", "חכמה"]) ∧
    (negligent true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JealousyOfTeachersIncreasesWisdom
