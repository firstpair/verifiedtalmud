import VerifiedTalmud.Catalog
/-! 123a:2–3. The flags mark garlic in the mortar and following Rabbi Neḥemya. With garlic it may be moved; without it, on the baraita’s view, it may not. The baraita is Rabbi Neḥemya’s, who allows moving a vessel only for its designated use; the other Tannaim would allow the empty mortar. -/
namespace Talmud.MortarWithGarlicInIt
open Catalog

def paragraph2 : List String := ["איתיביה", "אביי", "לרבה", "מדוכה", "אם", "יש", "בה", "שום", "מטלטלין", "אותה", "ואם", "לאו", "אין", "מטלטלין", "אותה"]
def paragraph3 : List String := ["א\"ל", "הא", "מני", "ר'", "נחמיה", "היא", "דאמר", "אין", "כלי", "ניטל", "אלא", "לצורך", "תשמישו"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayMoveMortar (hasGarlic followsNehemiah : Bool) : Bool := hasGarlic || !followsNehemiah

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["איתיביה", "אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 2 = ["לרבה", "מדוכה"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 19).take 3 = ["נחמיה", "היא", "דאמר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 3).take 12 = ["מדוכה", "אם", "יש", "בה", "שום", "מטלטלין", "אותה", "ואם", "לאו", "אין", "מטלטלין", "אותה"]) ∧
    (mayMoveMortar true n = true ∧ mayMoveMortar false true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 22).take 6 = ["אין", "כלי", "ניטל", "אלא", "לצורך", "תשמישו"]) ∧
    (mayMoveMortar false n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.MortarWithGarlicInIt
