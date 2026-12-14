import VerifiedTalmud.Catalog
/-! 140a:5. Rabbi Yoḥanan took up Rabbi Elazar’s view and Rabbi Elazar took up Shmuel’s. Rabbi Elazar, Rabbi Yoḥanan’s colleague, is taken as ben Pedat. Abaye and Rava both rule like Rabbi Yoḥanan, that is, like the view he adopted. -/
namespace Talmud.AsafoetidaViewsAdopted
open Catalog

def words : List String := ["קם", "רבי", "יוחנן", "בשיטתיה", "דר\"א", "קם", "רבי", "אלעזר", "בשיטתיה", "דשמואל", "אביי", "ורבא", "דאמרי", "תרוייהו", "הלכה", "כרבי", "יוחנן"]

abbrev adopted (p : Person) : Option Person := if p = «rabbi-yochanan-b-napacha» then some «rabbi-elazar-b-pedat» else if p = «rabbi-elazar-b-pedat» then some «shmuel-(amora)» else none
abbrev halakha : Person := «rabbi-yochanan-b-napacha»
abbrev rulers : List Person := [«abaye», «rava»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["קם", "רבי", "יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 3 = ["קם", "רבי", "אלעזר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["דשמואל"]) else
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 11).take 1 = ["ורבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["קם", "רבי", "יוחנן", "בשיטתיה"] ∧
     (words.drop 5).take 5 = ["קם", "רבי", "אלעזר", "בשיטתיה", "דשמואל"]) ∧
    (adopted «rabbi-yochanan-b-napacha» = some «rabbi-elazar-b-pedat» ∧ adopted «rabbi-elazar-b-pedat» = some «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 7 = ["אביי", "ורבא", "דאמרי", "תרוייהו", "הלכה", "כרבי", "יוחנן"]) ∧
    (rulers.length = 2 ∧ halakha = «rabbi-yochanan-b-napacha» ∧ adopted halakha = some «rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsafoetidaViewsAdopted
