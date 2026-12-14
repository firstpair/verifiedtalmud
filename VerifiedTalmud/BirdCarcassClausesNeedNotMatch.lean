import VerifiedTalmud.Catalog
/-! 105b:2–5. The first flag marks a person’s intention to eat it, the second contact with liquid. Among the thirteen rules of the kosher bird carcass, it requires intention but not wetting, so intention alone decides; the abbreviation ר"מ is Rabbi Meir, to whom the Gemara attributes the first clause. The first flag marks that the first clause is Rabbi Meir’s, the second that both clauses must share a tanna. The Gemara answers that each clause stands as it is, so the inference from the first clause to the second fails. -/
namespace Talmud.BirdCarcassClausesNeedNotMatch
open Catalog

def paragraph2 : List String := ["איתיביה", "שלשה", "עשר", "דברים", "נאמרו", "בנבלת", "עוף", "טהור", "וזה", "אחד", "מהן", "צריכה", "מחשבה", "ואין", "צריכה", "הכשר", "ומטמא", "טומאת", "אוכלין", "בכביצה", "מאי", "לאו", "ר\"מ", "היא"]
def paragraph3 : List String := ["לא", "רבנן", "היא"]
def paragraph4 : List String := ["והא", "קתני", "רישא", "צריכה", "מחשבה", "ואין", "צריכה", "הכשר", "ומאן", "שמעת", "ליה", "האי", "סברא", "ר\"מ", "ומדרישא", "ר\"מ", "סיפא", "נמי", "ר\"מ"]
def paragraph5 : List String := ["מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev susceptible (intent wetted : Bool) := intent && (wetted || !wetted)
abbrev sameTanna (firstClauseMeir mustMatch : Bool) := firstClauseMeir && mustMatch

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 22).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 7 = ["שלשה", "עשר", "דברים", "נאמרו", "בנבלת", "עוף", "טהור"]) ∧
    (susceptible true w = true ∧ susceptible false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 46).take 6 = ["מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא"]) ∧
    (sameTanna true false = false ∧ sameTanna true true = true ∧ sameTanna false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BirdCarcassClausesNeedNotMatch
