import VerifiedTalmud.Catalog
/-! 46b:6–7. The question was sent to Rav Naḥman bar Yaakov, whose name is abbreviated here. Rav Yosef cites Shmuel that he may testify, against a baraita that he may not. With produce on the land the sharecropper has an interest in the outcome. A witness who is not a sharecropper is unaffected. -/
namespace Talmud.SharecropperAsWitness
open Catalog

def paragraph6 : List String := ["שלח", "ליה", "ר\"נ", "בר", "רב", "חסדא", "לר\"נ", "בר", "יעקב", "ילמדנו", "רבינו", "אריס", "מעיד", "או", "אינו", "מעיד", "הוה", "יתיב", "רב", "יוסף", "קמיה", "אמר", "ליה", "הכי", "אמר", "שמואל", "אריס", "מעיד", "והתניא", "אינו", "מעיד"]
def paragraph7 : List String := ["לא", "קשיא", "הא", "דאיכא", "פירא", "בארעא", "והא", "דליכא", "פירא", "בארעא"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayTestify (sharecropper produceOnLand : Bool) := !(sharecropper && produceOnLand)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 18).take 3 = ["רב", "יוסף", "קמיה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 3 = ["אמר", "שמואל", "אריס"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 5 = ["אריס", "מעיד", "או", "אינו", "מעיד"]) ∧
    (mayTestify true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 8 = ["הא", "דאיכא", "פירא", "בארעא", "והא", "דליכא", "פירא", "בארעא"]) ∧
    (mayTestify s true = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SharecropperAsWitness
