import VerifiedTalmud.Catalog
/-! 25b:5–6. The Sages permitted benefit from a forbidden item in a time of danger; outside danger, benefit in the usual manner is forbidden. The flags mark danger and use in the usual manner of benefit. Ravina is left unnamed: the catalog does not yet separate the Ravina who was Mar bar Rav Ashi’s colleague. A high fever is also like a time of danger; on the alternative report he was not deriving benefit in the usual manner. Either answer makes the use permitted. -/
namespace Talmud.FeverCountsAsDanger
open Catalog

def paragraph5 : List String := ["מר", "בר", "רב", "אשי", "אשכחיה", "לרבינא", "דשייף", "לה", "לברתיה", "בגוהרקי", "דערלה", "אמר", "ליה", "אימור", "דאמור", "רבנן", "בשעת", "הסכנה", "שלא", "בשעת", "הסכנה", "מי", "אמור"]
def paragraph6 : List String := ["א\"ל", "האי", "אישתא", "צמירתא", "נמי", "כשעת", "הסכנה", "דמיא", "איכא", "דאמרי", "א\"ל", "מידי", "דרך", "הנאה", "קא", "עבידנא"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayBenefit (danger usualManner : Bool) : Bool := danger || !usualManner
abbrev dangerous (highFever lifeThreat : Bool) : Bool := highFever || lifeThreat

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 0).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 16).take 7 = ["בשעת", "הסכנה", "שלא", "בשעת", "הסכנה", "מי", "אמור"]) ∧
    (mayBenefit false true = false ∧ mayBenefit true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (l u d : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 24).take 7 = ["האי", "אישתא", "צמירתא", "נמי", "כשעת", "הסכנה", "דמיא"]) ∧
    (mayBenefit (dangerous true l) u = true ∧ mayBenefit d false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases u <;> cases d <;> decide

end Talmud.FeverCountsAsDanger
