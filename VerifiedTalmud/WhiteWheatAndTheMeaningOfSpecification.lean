import VerifiedTalmud.Catalog
/-! 14b:2–3. Codes zero and one mark absence and presence of a color description alone. Two marks express designation for worship. The reply counts even white wheat as unspecified in purpose. The proposed explanation that the buyer hopes for favorable treatment does not erase his stated purpose. Color alone never puts the request in the express category. -/
namespace Talmud.WhiteWheatAndTheMeaningOfSpecification
open Catalog

def paragraph2 : List String := ["מכלל", "דתרנגול", "אפי'", "סתמן", "נמי", "לא", "אמרי", "לעולם", "סתמן", "דקאמר", "חיטי", "חוורתא", "פירושן", "דקאמר", "לעבודת", "כוכבים"]
def paragraph3 : List String := ["ופירושן", "אצטריכא", "ליה", "סד\"א", "האי", "גברא", "לאו", "לעבודת", "כוכבים", "קא", "בעי", "אלא", "מיבק", "הוא", "דאביק", "בעבודת", "כוכבים", "וסבר", "כי", "היכי", "דההוא", "גברא", "אביק", "ביה", "כ\"ע", "נמי", "אביקו", "אימא", "הכי", "כי", "היכי", "דליתבו", "לי", "קמ\"ל"]

def words : List String := paragraph2 ++ paragraph3
abbrev explicit121 (white worship : Bool) := if worship then 2 else if white then 1 else 0

theorem textualCase  :
    ((words.drop 7).take 9 = ["לעולם", "סתמן", "דקאמר", "חיטי", "חוורתא", "פירושן", "דקאמר", "לעבודת", "כוכבים"]) ∧
    (explicit121 true false < 2 ∧ explicit121 true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w p : Bool) :
    ((words.drop 19).take 8 = ["סד\"א", "האי", "גברא", "לאו", "לעבודת", "כוכבים", "קא", "בעי"] ∧
     (words.drop 45).take 5 = ["כי", "היכי", "דליתבו", "לי", "קמ\"ל"]) ∧
    (explicit121 w p = 2 ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

end Talmud.WhiteWheatAndTheMeaningOfSpecification
