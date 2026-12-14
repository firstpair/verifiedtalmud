import VerifiedTalmud.Catalog
/-! 74a:7. Take the three hundred parasangs in Rav Safra’s story as a total divided into three equal parts. The story does not divide it. Count two eyes likened to two moons and two nostrils likened to two rivers of Sura. -/
namespace Talmud.SeaFishThreeHundred
open Catalog

def words : List String := ["רבי", "יוחנן", "משתעי", "זימנא", "חדא", "הוה", "קא", "אזלינן", "בספינתא", "וחזינן", "ההוא", "כוורא", "דאפקיה", "לרישיה", "מימא", "ודמיין", "עייניה", "כתרי", "סיהרי", "ונפוץ", "מיא", "מתרתי", "זימיה", "כתרי", "מברי", "דסורא", "רב", "ספרא", "משתעי", "זימנא", "חדא", "הוה", "קא", "אזלינן", "בספינתא", "וחזינן", "ההוא", "כוורא", "דאפקיה", "לרישיה", "מימא", "והוה", "ליה", "קרני", "וחקיק", "עליה", "אנא", "בריה", "קלה", "שבים", "והוינא", "תלת", "מאה", "פרסי", "ואזילנא", "לפומא", "דלויתן", "אמר", "רב", "אשי", "ההוא", "עיזא", "דימא", "הוא", "דבחישא", "ואית", "לה", "קרני"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rav-safra» then decide ((words.drop 27).take 1 = ["ספרא"]) else
  if p = «rav-ashi» then decide ((words.drop 59).take 1 = ["אשי"]) else
  false

theorem textualCase (n h : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 50).take 4 = ["והוינא", "תלת", "מאה", "פרסי"]) ∧
    (n = 300 → 3*h = n → h = 100) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e s : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 17).take 2 = ["כתרי", "סיהרי"] ∧
     (words.drop 23).take 3 = ["כתרי", "מברי", "דסורא"]) ∧
    (e = 2 → s = 2 → e + s = 4 ∧ e = s) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SeaFishThreeHundred
