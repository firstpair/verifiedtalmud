import VerifiedTalmud.Catalog
/-! 20a:16. He pays the benefit, how much one would pay to feed one’s animal suitable food, not the value of the grain. The baraita supports Rava. He is exempt, since there was no benefit. -/
namespace Talmud.BenefitFromUnusualFood
open Catalog

def words : List String := ["תניא", "כוותיה", "דרבא", "אם", "נהנית", "משלמת", "מה", "שנהנית", "כיצד", "אכלה", "קב", "או", "קביים", "אין", "אומרים", "תשלם", "דמיהן", "אלא", "אומדין", "כמה", "אדם", "רוצה", "להאכיל", "לבהמתו", "דבר", "הראוי", "לה", "אע\"פ", "שאינו", "רגיל", "לפיכך", "אכלה", "חטין", "או", "דבר", "הרע", "לה", "פטורה"]

abbrev pays (benefit : Nat) (harmful : Bool) : Nat := if harmful then 0 else benefit

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["דרבא"]) else
  false

theorem textualCase (b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 6 = ["אין", "אומרים", "תשלם", "דמיהן", "אלא", "אומדין"]) ∧
    (pays b false = b) := by
  refine ⟨by decide, ?_⟩
  simp [pays]

theorem consequence (b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 31).take 7 = ["אכלה", "חטין", "או", "דבר", "הרע", "לה", "פטורה"]) ∧
    (pays b true = 0) := by
  refine ⟨by decide, ?_⟩
  simp [pays]

end Talmud.BenefitFromUnusualFood
