import VerifiedTalmud.Catalog
/-! 64b:1–2. He is presumed to have brothers but not children, and he says he has children; he could have released his wife from levirate marriage by divorcing her. The first flag says he could divorce her, the second that he claims children. The first flag says a migo counts like witnesses, the second that he is presumed to have brothers. For Rabbi a migo is like witnesses and uproots the presumption; for Rabbi Natan it is only like a presumption and does not wholly uproot another. -/
namespace Talmud.MigoAsWitnessOrPresumption
open Catalog

def paragraph1 : List String := ["דמוחזק", "לן", "באחי", "ולא", "מוחזק", "לן", "בבני", "דאמרינן", "מה", "לי", "לשקר", "מאי", "קאמר", "למיפטרה", "מיבם", "מצי", "אמר", "פטרנא", "לך", "בגיטא"]
def paragraph2 : List String := ["רבי", "סבר", "מה", "לי", "לשקר", "כי", "עדים", "דמי", "ואתו", "עדים", "עקרי", "חזקה", "ורבי", "נתן", "סבר", "מה", "לי", "לשקר", "כי", "חזקה", "דמי", "לא", "אתי", "חזקה", "ועקרה", "חזקה", "לגמרי"]

def words : List String := paragraph1 ++ paragraph2
abbrev hasMigo (couldDivorce claimsChildren : Bool) : Bool := couldDivorce && claimsChildren
abbrev husbandBelieved (migoAsWitnesses presumedBrothers : Bool) : Bool := migoAsWitnesses || !presumedBrothers

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 20).take 3 = ["רבי", "סבר", "מה"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 32).take 3 = ["ורבי", "נתן", "סבר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 15).take 5 = ["מצי", "אמר", "פטרנא", "לך", "בגיטא"]) ∧
    (hasMigo true true = true ∧ hasMigo false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 32).take 9 = ["ורבי", "נתן", "סבר", "מה", "לי", "לשקר", "כי", "חזקה", "דמי"]) ∧
    (husbandBelieved true p = true ∧ husbandBelieved false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MigoAsWitnessOrPresumption
