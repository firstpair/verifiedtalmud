import VerifiedTalmud.Catalog
/-! 22a:3–4. The flags mark that the sciatic nerve was permitted for benefit together with the carcass, and that sinews impart flavor. Rabbi Yitzḥak Nappaḥa objects that a thigh may be sent to a gentile with its sciatic nerve inside, so benefit from an eating prohibition is allowed. Rabbi Abbahu holds that when the carcass was permitted for benefit, its fat and its sinews were permitted with it, so benefit is allowed even if sinews impart flavor. -/
namespace Talmud.SciaticNerveAndBenefitFromCarcass
open Catalog

def paragraph3 : List String := ["מתיב", "רבי", "יצחק", "נפחא", "והרי", "גיד", "הנשה", "דרחמנא", "אמר", "(בראשית", "לב,", "לג)", "על", "כן", "לא", "יאכלו", "בני", "ישראל", "את", "גיד", "הנשה", "ותנן", "שולח", "אדם", "ירך", "לנכרי", "וגיד", "הנשה", "בתוכו", "מפני", "שמקומו", "ניכר"]
def paragraph4 : List String := ["קסבר", "ר'", "אבהו", "כשהותרה", "נבילה", "היא", "וחלבה", "וגידה", "הותרה", "הניחא", "למאן", "דאמר", "יש", "בגידין", "בנותן", "טעם", "אלא", "למאן", "דאמר", "אין", "בגידין", "בנותן", "טעם", "מאי", "איכא", "למימר"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayBenefit (permittedWithCarcass sinewGivesFlavor : Bool) : Bool := permittedWithCarcass || !sinewGivesFlavor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 2).take 1 = ["יצחק"]) else
  if p = «rabbi-abahu» then decide ((words.drop 34).take 1 = ["אבהו"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 7 = ["מתיב", "רבי", "יצחק", "נפחא", "והרי", "גיד", "הנשה"]) ∧
    (mayBenefit p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 35).take 6 = ["כשהותרה", "נבילה", "היא", "וחלבה", "וגידה", "הותרה"]) ∧
    (mayBenefit true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SciaticNerveAndBenefitFromCarcass
