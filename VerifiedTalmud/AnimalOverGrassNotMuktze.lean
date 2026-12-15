import VerifiedTalmud.Catalog
/-! 122a:7. Over grass, even attached grass, says Rav Huna in the name of Rabbi Ḥanina (taken as Rabbi Ḥanina bar Ḥama); the flags mark grass and muktze. Over muktze, since he stands in front of it and it goes and eats. -/
namespace Talmud.AnimalOverGrassNotMuktze
open Catalog

def words : List String := ["איני", "והאמר", "רב", "הונא", "אמר", "רבי", "חנינא", "מעמיד", "אדם", "בהמתו", "על", "גבי", "עשבים", "בשבת", "אבל", "לא", "על", "גבי", "מוקצה", "בשבת", "דקאים", "לה", "באפה", "ואזלא", "היא", "ואכלה"]

abbrev mayPosition (overGrass overMuktze : Bool) : Bool := overGrass && !overMuktze

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 2 = ["רב", "הונא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 5).take 2 = ["רבי", "חנינא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 7).take 7 = ["מעמיד", "אדם", "בהמתו", "על", "גבי", "עשבים", "בשבת"]) ∧
    (mayPosition true false = true ∧ mayPosition false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 14).take 6 = ["אבל", "לא", "על", "גבי", "מוקצה", "בשבת"]) ∧
    (mayPosition g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AnimalOverGrassNotMuktze
