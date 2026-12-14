import VerifiedTalmud.Catalog
/-! 36a:14–16. The first flag marks pregnancy at the ḥalitza, the second the miscarriage; the ḥalitza of a pregnant woman is no ḥalitza, so after a miscarriage she needs ḥalitza from the brothers. Stated as inheritance (first flag) it is void; written as a gift (second flag) anywhere in the will, it stands. -/
namespace Talmud.HalitzaOfAPregnantWoman
open Catalog

def paragraph14 : List String := ["תניא", "כוותיה", "דריש", "לקיש", "החולץ", "למעוברת", "והפילה", "צריכה", "חליצה", "מן", "האחין"]
def paragraph15 : List String := ["אמר", "רבא", "הלכתא", "כוותיה", "דר\"ל", "בהני", "תלת", "חדא", "הא", "דאמרן", "אידך", "דתנן", "המחלק", "נכסיו", "על", "פיו", "ריבה", "לאחד", "ומיעט", "לאחד", "והשוה", "להם", "את", "הבכור", "דבריו", "קיימין"]
def paragraph16 : List String := ["ואם", "אמר", "משום", "ירושה", "לא", "אמר", "כלום", "כתב", "בין", "בתחלה", "בין", "בסוף", "בין", "באמצע", "משום", "מתנה", "דבריו", "קיימין"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev needsSecondHalitza (pregnantAtHalitza miscarried : Bool) := pregnantAtHalitza && miscarried
abbrev divisionStands (statedAsInheritance writtenAsGift : Bool) := writtenAsGift || !statedAsInheritance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 4 = ["תניא", "כוותיה", "דריש", "לקיש"]) else
  if p = «rava» then decide ((words.drop 11).take 3 = ["אמר", "רבא", "הלכתא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 7 = ["החולץ", "למעוברת", "והפילה", "צריכה", "חליצה", "מן", "האחין"]) ∧
    (needsSecondHalitza true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 51).take 4 = ["משום", "מתנה", "דבריו", "קיימין"]) ∧
    (divisionStands true true = true ∧ divisionStands true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalitzaOfAPregnantWoman
