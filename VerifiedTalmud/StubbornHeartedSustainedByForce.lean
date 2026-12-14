import VerifiedTalmud.Catalog
/-! 17b:2. The first flag marks the stubborn-hearted, the righteous of the verse; the second marks the second view, that the world is sustained by their merit while they are not sustained even by their own. The first view, that they are sustained by force, is the second flag false. One version gives the dispute to Rav and Shmuel, another to Rabbi Yoḥanan and Rabbi Elazar; the passage does not decide which of each pair holds which view. Rav Yehuda’s citation of Rav closes the paragraph. -/
namespace Talmud.StubbornHeartedSustainedByForce
open Catalog

def words : List String := ["שמעו", "אלי", "אבירי", "לב", "הרחוקים", "מצדקה", "רב", "ושמואל", "ואמרי", "לה", "רבי", "יוחנן", "ורבי", "אלעזר", "חד", "אמר", "כל", "העולם", "כולו", "נזונין", "בצדקה", "והם", "נזונין", "בזרוע", "וחד", "אמר", "כל", "העולם", "כולו", "נזונין", "בזכותם", "והם", "אפילו", "בזכות", "עצמן", "אין", "נזונין", "כדרב", "יהודה", "אמר", "רב"]

abbrev sustainedByMerit (stubbornHearted secondView : Bool) := !(stubbornHearted && secondView)
def firstOfPair (altVersion : Bool) : Person := if altVersion then «rabbi-yochanan-b-napacha» else «rav»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 3 = ["רב", "ושמואל", "ואמרי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 3 = ["ושמואל", "ואמרי", "לה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 3 = ["רבי", "יוחנן", "ורבי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 12).take 3 = ["ורבי", "אלעזר", "חד"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 37).take 3 = ["כדרב", "יהודה", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 31).take 6 = ["והם", "אפילו", "בזכות", "עצמן", "אין", "נזונין"]) ∧
    (sustainedByMerit true true = false ∧ sustainedByMerit s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 8 = ["רב", "ושמואל", "ואמרי", "לה", "רבי", "יוחנן", "ורבי", "אלעזר"]) ∧
    (firstOfPair false = «rav» ∧ firstOfPair true = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StubbornHeartedSustainedByForce
