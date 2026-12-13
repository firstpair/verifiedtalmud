import VerifiedTalmud.Catalog
/-! 108b:3. Taking the brine expressly allowed at the end as a common exception, Rav Yehuda’s permissive reading differs from Rabba’s precisely outside it. Rabbi Yoḥanan agrees with Rabba. If the final list of permitted cases is exhaustive, a permissive reading for ordinary brine can fit it only by including the case in that list. -/
namespace Talmud.YoseAndTheBrineQuestion
open Catalog

def words : List String := ["א\"ר", "יוסי", "והלא", "הוא", "הילמי", "בין", "מרובין", "בין", "מועטין:", "איבעיא", "להו", "רבי", "יוסי", "לאסור", "או", "להתיר", "אמר", "רב", "יהודה", "להתיר", "מדלא", "קתני", "רבי", "יוסי", "אוסר", "א\"ל", "רבה", "הא", "מדקתני", "סיפא", "ואלו", "הן", "מי", "מלח", "המותרין", "מכלל", "דר'", "יוסי", "לאסור", "אלא", "אמר", "רבה", "לאסור", "וכן", "אמר", "רבי", "יוחנן", "לאסור"]

def permits (reader : Person) (exception : Bool) := decide (reader = «rav-yehudah-b-yechezkel») || exception

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 11).take 2 = ["רבי", "יוסי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 17).take 2 = ["רב", "יהודה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 26).take 1 = ["רבה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 45).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 4 = ["אמר", "רב", "יהודה", "להתיר"] ∧
     (words.drop 39).take 9 = ["אלא", "אמר", "רבה", "לאסור", "וכן", "אמר", "רבי", "יוחנן", "לאסור"]) ∧
    ((permits «rav-yehudah-b-yechezkel» e ≠ permits «rabbah-b-nachmani» e ↔ e = false) ∧ permits «rabbi-yochanan-b-napacha» e = permits «rabbah-b-nachmani» e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 5 = ["ואלו", "הן", "מי", "מלח", "המותרין"] ∧
     (words.drop 35).take 4 = ["מכלל", "דר'", "יוסי", "לאסור"]) ∧
    ((permits «rav-yehudah-b-yechezkel» e = true → permits «rabbi-yochanan-b-napacha» e = true) ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.YoseAndTheBrineQuestion
