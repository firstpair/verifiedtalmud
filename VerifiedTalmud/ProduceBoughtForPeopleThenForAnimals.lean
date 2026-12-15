import VerifiedTalmud.Catalog
/-! 7b:3. The flags mark produce bought first for people and later redirected to animals. Rabbi Yoḥanan says only then must it be tithed; produce bought for an animal from the start is exempt. Rabbi Yoḥanan limits the exemption to produce bought for the animal from the start. -/
namespace Talmud.ProduceBoughtForPeopleThenForAnimals
open Catalog

def words : List String := ["התם", "הא", "אתמר", "עלה", "אמר", "רבי", "יוחנן", "לא", "שנו", "אלא", "שלקחן", "מתחלה", "לבהמה", "אבל", "לקחן", "מתחלה", "לאדם", "ונמלך", "עליהם", "לבהמה", "חייב", "לעשר", "והתניא", "הלוקח", "פירות", "מן", "השוק", "לאכילה", "ונמלך", "עליהן", "לבהמה", "הרי", "זה", "לא", "יתן", "לא", "לפני", "בהמתו", "ולא", "לפני", "בהמת", "חברו", "אלא", "אם", "כן", "עישר"]

abbrev mustTithe (forPeople reconsidered : Bool) : Bool := forPeople && reconsidered
abbrev source : Person := «rabbi-yochanan-b-napacha»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 9 = ["אבל", "לקחן", "מתחלה", "לאדם", "ונמלך", "עליהם", "לבהמה", "חייב", "לעשר"]) ∧
    (mustTithe true r = r ∧ mustTithe false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 6 = ["אמר", "רבי", "יוחנן", "לא", "שנו", "אלא"]) ∧
    (source = «rabbi-yochanan-b-napacha» ∧ mustTithe true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProduceBoughtForPeopleThenForAnimals
