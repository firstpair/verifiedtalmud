import VerifiedTalmud.Catalog
/-! 62a:15–17. The baraita he cites calls a man modest only if he is modest in the restroom, which the eulogizer could not know. The first flag is modesty in the restroom; the second that he relieves himself at night where he does by day. One who goes at night to the same distant place he uses by day. -/
namespace Talmud.ModestInTheRestroom
open Catalog

def paragraph15 : List String := ["ההוא", "ספדנא", "דנחית", "קמיה", "דרב", "נחמן", "אמר", "האי", "צנוע", "באורחותיו", "הוה", "א\"ל", "רב", "נחמן", "את", "עיילת", "בהדיה", "לבית", "הכסא", "וידעת", "אי", "צנוע", "אי", "לא", "דתניא", "אין", "קורין", "צנוע", "אלא", "למי", "שצנוע", "בבית", "הכסא"]
def paragraph16 : List String := ["ורב", "נחמן", "מאי", "נפקא", "ליה", "מיניה", "משום", "דתניא", "כשם", "שנפרעין", "מן", "המתים", "כך", "נפרעין", "מן", "הספדנין", "ומן", "העונין", "אחריהן"]
def paragraph17 : List String := ["תנו", "רבנן", "איזהו", "צנוע", "זה", "הנפנה", "בלילה", "במקום", "שנפנה", "ביום"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev modest (privateInRestroom sameAtNight : Bool) := privateInRestroom && sameAtNight

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 3 = ["קמיה", "דרב", "נחמן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 25).take 8 = ["אין", "קורין", "צנוע", "אלא", "למי", "שצנוע", "בבית", "הכסא"]) ∧
    (modest false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 56).take 6 = ["זה", "הנפנה", "בלילה", "במקום", "שנפנה", "ביום"]) ∧
    (modest p true = p ∧ modest p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ModestInTheRestroom
