import VerifiedTalmud.Catalog
/-! 100b:15. Reading 2 (Rabbi Yannai) is the fastidious man; reading 3 (Rabbi Yoḥanan) is the compassionate man. Reading 1, the man with a bad wife, is Rabbi Ḥanina’s, who is not linked because the name has several bearers. Rabbi Yehoshua ben Levi’s reading continues on the next page. The flags mark following Rabbi Yoḥanan and sensing the world’s suffering. The cruel man, who senses none, feasts always. -/
namespace Talmud.PoorDaysAndTheCompassionate
open Catalog

def words : List String := ["רבי", "חנינא", "אומר", "כל", "ימי", "עני", "רעים", "זה", "מי", "שיש", "לו", "אשה", "רעה", "וטוב", "לב", "משתה", "תמיד", "זה", "שיש", "לו", "אשה", "טובה", "רבי", "ינאי", "אומר", "כל", "ימי", "עני", "רעים", "זה", "אסטניס", "וטוב", "לב", "משתה", "תמיד", "זה", "שדעתו", "יפה", "רבי", "יוחנן", "אמר", "כל", "ימי", "עני", "רעים", "זה", "רחמני", "וטוב", "לב", "משתה", "תמיד", "זה", "אכזרי", "רבי", "יהושע", "בן", "לוי", "אמר", "כל", "ימי", "עני", "רעים", "זה"]

abbrev poorIs (p : Person) : Nat := if p = «rabbi-yannai» then 2 else if p = «rabbi-yochanan-b-napacha» then 3 else 0
abbrev feastsAlways (followsYohanan sensesSuffering : Bool) := followsYohanan && !sensesSuffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 22).take 3 = ["רבי", "ינאי", "אומר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 3 = ["רבי", "יוחנן", "אמר"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 53).take 5 = ["רבי", "יהושע", "בן", "לוי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 29).take 9 = ["זה", "אסטניס", "וטוב", "לב", "משתה", "תמיד", "זה", "שדעתו", "יפה"]) ∧
    (poorIs «rabbi-yannai» = 2 ∧ poorIs «rabbi-yochanan-b-napacha» = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 45).take 8 = ["זה", "רחמני", "וטוב", "לב", "משתה", "תמיד", "זה", "אכזרי"]) ∧
    (feastsAlways true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PoorDaysAndTheCompassionate
