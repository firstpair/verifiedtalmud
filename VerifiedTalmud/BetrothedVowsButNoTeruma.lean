import VerifiedTalmud.Catalog
/-! 73b:5. The first flag says she is only betrothed; the second that she vowed with her husband in mind, as every woman does. Vowing on the husband’s mind does not make her fully married. Rabbi Eliezer is taken as Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.BetrothedVowsButNoTeruma
open Catalog

def words : List String := ["ועד", "כאן", "לא", "שמעת", "ליה", "לר'", "אליעזר", "אלא", "גבי", "נדרים", "כדרב", "פנחס", "משמיה", "דרבא", "דאמר", "כל", "הנודרת", "על", "דעת", "בעלה", "היא", "נודרת", "אבל", "תרומה", "אפילו", "מדרבנן", "נמי", "לא", "אכלה"]

abbrev husbandAnnuls (betrothed vowedOnHisMind : Bool) := !betrothed || vowedOnHisMind
abbrev eatsTeruma (betrothed fullyMarried : Bool) := !betrothed || fullyMarried

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 4 = ["אליעזר", "אלא", "גבי", "נדרים"]) else
  if p = «rav-pinehas» then decide ((words.drop 10).take 2 = ["כדרב", "פנחס"]) else
  if p = «rava» then decide ((words.drop 12).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-pinehas» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 7 = ["כל", "הנודרת", "על", "דעת", "בעלה", "היא", "נודרת"]) ∧
    (husbandAnnuls true v = v ∧ husbandAnnuls false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-pinehas» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 7 = ["אבל", "תרומה", "אפילו", "מדרבנן", "נמי", "לא", "אכלה"]) ∧
    (eatsTeruma true m = m ∧ eatsTeruma true false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BetrothedVowsButNoTeruma
