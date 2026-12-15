import VerifiedTalmud.Catalog
/-! 12b:4. Restrict to the stated interval before his return. The contrast concerns his own words rather than an agent’s powers. Read the abbreviation as Rabbi Eliezer in the cited mishna. True for the act denotes prospective annulment. -/
namespace Talmud.FutureRatificationAndAnnulment
open Catalog

def words : List String := ["טעמא", "דאמר", "רחמנא", "אישה", "יקימנו", "ואישה", "יפירנו", "הא", "לאו", "הכי", "אפוטרופוס", "מיפר", "ואילו", "גבי", "דידיה", "תניא", "האומר", "לאשתו", "כל", "נדרים", "שתדורי", "מכאן", "ועד", "שאבא", "ממקום", "פלוני", "יהו", "קיימין", "לא", "אמר", "כלום", "הרי", "הן", "מופרין", "ר\"א", "אומר", "מופר", "וחכ\"א", "אינו", "מופר"]

abbrev effective (eliezer annul : Bool) := eliezer && annul

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 34).take 1 = ["ר\"א"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 15 = ["האומר", "לאשתו", "כל", "נדרים", "שתדורי", "מכאן", "ועד", "שאבא", "ממקום", "פלוני", "יהו", "קיימין", "לא", "אמר", "כלום"]) ∧
    (effective e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 31).take 9 = ["הרי", "הן", "מופרין", "ר\"א", "אומר", "מופר", "וחכ\"א", "אינו", "מופר"]) ∧
    (effective true a ≠ effective false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FutureRatificationAndAnnulment
