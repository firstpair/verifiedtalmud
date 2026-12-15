import VerifiedTalmud.Catalog
/-! 46a:6–7. The first flag marks a preceding miscarriage in the form of an animal, beast or bird, the second following the Rabbis. For Rabbi Meir the next son is a firstborn for inheritance but not for the priest. The Rabbis exempt him only if the miscarriage had a human form, so after an animal form he must be redeemed. -/
namespace Talmud.FirstbornAfterAMiscarriage
open Catalog

def paragraph6 : List String := ["איזהו", "בכור", "לנחלה", "ואינו", "בכור", "לכהן", "הבא", "אחר", "נפלים", "אע\"פ", "שיצא", "את", "ראשו", "חי", "ובן", "תשעה", "שיצא", "ראשו", "מת", "המפלת", "כמין", "בהמה", "חיה", "ועוף", "דברי", "רבי", "מאיר"]
def paragraph7 : List String := ["וחכ\"א", "עד", "שיהא", "בו", "מצורת", "אדם", "המפלת", "סנדל", "או", "שליא", "או", "שפיר", "מרוקם", "והיוצא", "מחותך", "הבא", "אחריהם", "בכור", "לנחלה", "ואין", "בכור", "לכהן"]

def words : List String := paragraph6 ++ paragraph7
abbrev exemptFromRedemption (afterAnimalForm rabbisView : Bool) : Bool := afterAnimalForm && !rabbisView
abbrev firstView : Person := «rabbi-meir»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 24).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 8 = ["המפלת", "כמין", "בהמה", "חיה", "ועוף", "דברי", "רבי", "מאיר"]) ∧
    (firstView = «rabbi-meir» ∧ exemptFromRedemption true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 28).take 5 = ["עד", "שיהא", "בו", "מצורת", "אדם"]) ∧
    (exemptFromRedemption true true = false ∧ exemptFromRedemption false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornAfterAMiscarriage
