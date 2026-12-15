import VerifiedTalmud.Catalog
/-! 28a:1–4. Count days only, using the aligned reading of the additional expression. Both comparisons include one intervening night. Compare the two textual grounds offered for giving a blemished firstborn to a priest. -/
namespace Talmud.TwoUsesOfTheAdditionalFirstbornPhrase
open Catalog

def paragraph1 : List String := ["ואידך", "אי", "מהתם", "איכא", "למימר", "חזה", "ושוק", "של", "תודה"]
def paragraph2 : List String := ["ואידך", "אמר", "קרא", "לך", "יהיה", "הוסיף", "לך", "הכתוב", "הויה", "אחרת", "בבכור"]
def paragraph3 : List String := ["ואידך", "הא", "מהתם", "איכא", "למימר", "האי", "יהיה", "לך", "לימד", "על", "בכור", "בעל", "מום", "שנותנו", "לכהן", "שלא", "מצינו", "לו", "בכל", "התורה", "כולה"]
def paragraph4 : List String := ["ואידך", "אמר", "ובשרם", "אחד", "תם", "ואחד", "בעל", "מום", "ואידך", "ובשרם", "דהני", "בכורות", "דכולהו", "ישראל", "קאמר:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev days (extraDay : Bool) : Nat := if extraDay then 2 else 1
abbrev giftGround (extraForGift pluralBoth : Bool) := extraForGift || pluralBoth

theorem textualCase  :
    ((words.drop 5).take 4 = ["חזה", "ושוק", "של", "תודה"] ∧
     (words.drop 14).take 6 = ["הוסיף", "לך", "הכתוב", "הויה", "אחרת", "בבכור"]) ∧
    (days true = days false + 1 ∧ days true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 28).take 7 = ["לימד", "על", "בכור", "בעל", "מום", "שנותנו", "לכהן"] ∧
     (words.drop 43).take 6 = ["ובשרם", "אחד", "תם", "ואחד", "בעל", "מום"]) ∧
    (giftGround false p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoUsesOfTheAdditionalFirstbornPhrase
