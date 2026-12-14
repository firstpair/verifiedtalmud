import VerifiedTalmud.Catalog
/-! 32a:2–4. A minor boy may be found to be a eunuch and a minor girl sterile, so they would have had forbidden relations without a mitzva. The first flag marks a minor; the second that one follows the majority. The Rabbis follow the majority: most minor boys are not eunuchs and most minor girls are not sterile, so levirate marriage is allowed. -/
namespace Talmud.MinorsLestFoundSterile
open Catalog

def paragraph2 : List String := ["אמרו", "לו", "לר\"מ", "יפה", "אמרת", "שאין", "חולצין", "איש", "כתוב", "בפרשה", "ומקשינן", "אשה", "לאיש", "ומה", "טעם", "אין", "מיבמין"]
def paragraph3 : List String := ["אמר", "להן", "קטן", "שמא", "ימצא", "סריס", "קטנה", "שמא", "תמצא", "אילונית", "ונמצאו", "פוגעין", "בערוה", "שלא", "במקום", "מצוה"]
def paragraph4 : List String := ["ורבנן", "זיל", "בתר", "רובא", "דקטנים", "ורוב", "קטנים", "לאו", "סריסים", "נינהו", "זיל", "בתר", "רובא", "דקטנות", "ורוב", "קטנות", "לאו", "אילונית", "נינהו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mayYibum (minor followMajority : Bool) := !minor || followMajority

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 3 = ["אמרו", "לו", "לר\"מ"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 4 = ["קטן", "שמא", "ימצא", "סריס"]) ∧
    (mayYibum true false = false ∧ mayYibum false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 34).take 4 = ["זיל", "בתר", "רובא", "דקטנים"]) ∧
    (mayYibum true true = true ∧ mayYibum k true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.MinorsLestFoundSterile
