import VerifiedTalmud.Catalog
/-! 95a:1–2. Mouth. Dancing ship. -/
namespace Talmud.ShowbreadLikeDancingShip
open Catalog

def paragraph1 : List String := ["מיתיבי", "כמין", "כוורת", "היה", "לה", "בתנור", "ודומה", "כמין", "טבלא", "מרובעת", "אימא", "ופיה", "דומה", "כמין", "טבלא", "מרובעת"]
def paragraph2 : List String := ["תניא", "כמאן", "דאמר", "כמין", "ספינה", "רוקדת", "דתניא", "ארבעה", "סניפין", "של", "זהב", "היו", "שם", "מפוצלין", "מראשיהן", "כמין", "דקרנין", "היו", "שסומכין", "בהן", "את", "הלחם", "שהוא", "דומה", "כמין", "ספינה", "רוקדת"]

def words : List String := paragraph1 ++ paragraph2
abbrev ship5232 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 5 = ["ופיה", "דומה", "כמין", "טבלא", "מרובעת"]) ∧
    (ship5232 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 5 = ["שהוא", "דומה", "כמין", "ספינה", "רוקדת"]) ∧
    (ship5232 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShowbreadLikeDancingShip
