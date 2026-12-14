import VerifiedTalmud.Catalog
/-! 95b:14–15. The first flag marks that the owner was working with the borrower for a moment after the animal left the lender’s domain, the second that he was with him at the borrowing. The second baraita exempts him if the owner was with it even for one moment, against Rav Hamnuna, who is left unnamed since the catalog’s two entries for him cannot be told apart. The number names the Tanna: 1 Rabbi Yoshiah, 2 Rabbi Yonatan. Abaye follows Rabbi Yoshiah and Rava follows Rabbi Yonatan, the Tanna, each explaining the verses by his master’s method. -/
namespace Talmud.OwnerWithItForOneMoment
open Catalog

def paragraph14 : List String := ["ותניא", "אידך", "ממשמע", "שנאמר", "בעליו", "אין", "עמו", "שלם", "ישלם", "איני", "יודע", "שאם", "בעליו", "עמו", "לא", "ישלם", "אלא", "מה", "ת\"ל", "אם", "בעליו", "עמו", "לומר", "לך", "כיון", "שיצאה", "מרשות", "משאיל", "שעה", "אחת", "בבעלים", "ומתה", "פטור", "תיובתא", "דרב", "המנונא", "תיובתא"]
def paragraph15 : List String := ["אביי", "סבר", "לה", "כר'", "יאשיה", "ומתרץ", "לקראי", "כר'", "יאשיה", "רבא", "סבר", "לה", "כר'", "יונתן", "ומתרץ", "לקראי", "כר'", "יונתן"]

def words : List String := paragraph14 ++ paragraph15
abbrev exempt (ownerAtSomeMoment ownerAtBorrowing : Bool) := ownerAtSomeMoment || ownerAtBorrowing
abbrev authority (abayeSide ravaSide : Bool) : Nat := if abayeSide then 1 else if ravaSide then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 37).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 46).take 2 = ["רבא", "סבר"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 41).take 1 = ["יאשיה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 50).take 1 = ["יונתן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 24).take 9 = ["כיון", "שיצאה", "מרשות", "משאיל", "שעה", "אחת", "בבעלים", "ומתה", "פטור"]) ∧
    (exempt true b = true ∧ exempt false true = true ∧ exempt false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 37).take 3 = ["אביי", "סבר", "לה"]) ∧
    (authority true false = 1 ∧ authority false true = 2 ∧ authority false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OwnerWithItForOneMoment
