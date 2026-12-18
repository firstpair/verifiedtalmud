import VerifiedTalmud.Catalog
/-! 91a:11–12. The flag says whether the blow struck the organ itself; a blow beside the eye or ear does not free him. The flag says whether he seized the victim before blowing in his ear. -/
namespace Talmud.FrightAndTheSlave
open Catalog

def paragraph11 : List String := ["תא", "שמע", "הכהו", "על", "עינו", "וסימאו", "על", "אזנו", "וחירשו", "עבד", "יוצא", "בהן", "לחירות", "כנגד", "עינו", "ואינו", "רואה", "כנגד", "אזנו", "ואינו", "שומע", "אין", "עבד", "יוצא", "בהן", "לחירות", "מאי", "טעמא", "לאו", "משום", "דבעינן", "אומדנא", "ושמע", "מינה", "יש", "אומדנא", "לנזקין"]
def paragraph12 : List String := ["לא", "משום", "דאמרינן", "הוא", "דאבעית", "נפשיה", "כדתניא", "המבעית", "את", "חבירו", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים", "כיצד", "תקע", "באזנו", "וחירשו", "פטור", "אחזו", "ותקע", "באזנו", "וחירשו", "חייב"]

def words : List String := paragraph11 ++ paragraph12
abbrev freed2387 (struckOrgan : Bool) : Bool := struckOrgan
abbrev liable2387 (seized : Bool) : Bool := seized

theorem textualCase  :
    ((words.drop 2).take 11 = ["הכהו", "על", "עינו", "וסימאו", "על", "אזנו", "וחירשו", "עבד", "יוצא", "בהן", "לחירות"]) ∧
    (freed2387 true = true ∧ freed2387 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 54).take 9 = ["תקע", "באזנו", "וחירשו", "פטור", "אחזו", "ותקע", "באזנו", "וחירשו", "חייב"]) ∧
    (liable2387 false = false ∧ liable2387 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FrightAndTheSlave
