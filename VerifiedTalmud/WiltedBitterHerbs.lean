import VerifiedTalmud.Catalog
/-! 39b:7–8. The flags mark fresh and wilted herbs. For the Rabbis fresh or wilted herbs serve, dried do not; Rabbi Meir allows dried too. The flags mark a bitter taste and pickling. Whatever has the taste may be used, whatever lacks it may not; the baraita adds that pickled herbs do not serve. Rabbi Eliezer son of Rabbi Tzadok is left unnamed under the project convention. -/
namespace Talmud.WiltedBitterHerbs
open Catalog

def paragraph7 : List String := ["מיתיבי", "יוצאין", "בהן", "ובקלח", "שלהן", "בין", "לחין", "בין", "יבשין", "דברי", "ר'", "מאיר", "וחכ\"א", "לחין", "יוצאין", "בהן", "יבשין", "אין", "יוצאין", "בהן", "ושוין", "שיוצאין", "בהן", "כמושין", "אבל", "לא", "כבושין", "ולא", "שלוקין", "ולא", "מבושלין"]
def paragraph8 : List String := ["כללו", "של", "דבר", "כל", "שיש", "בו", "טעם", "מרור", "יוצאין", "בו", "וכל", "שאין", "בו", "טעם", "מרור", "אין", "יוצאין", "בו", "תרגומא", "אקלח", "ת\"ר", "אין", "יוצאין", "בהן", "כמושין", "משום", "ר\"א", "בר'", "צדוק", "אמרו", "יוצאין", "בהן", "כמושין"]

def words : List String := paragraph7 ++ paragraph8
abbrev sagesFulfill (fresh wilted : Bool) : Bool := fresh || wilted
abbrev usable (bitterTaste pickled : Bool) : Bool := bitterTaste && !pickled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 3 = ["דברי", "ר'", "מאיר"]) else
  false

theorem textualCase (f w : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 7 = ["בין", "לחין", "בין", "יבשין", "דברי", "ר'", "מאיר"]) ∧
    (sagesFulfill f w = true ↔ f = true ∨ w = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

theorem consequence (t k : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 9 = ["כללו", "של", "דבר", "כל", "שיש", "בו", "טעם", "מרור", "יוצאין"]) ∧
    (usable false k = false ∧ usable t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases k <;> decide

end Talmud.WiltedBitterHerbs
