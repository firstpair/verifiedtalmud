import VerifiedTalmud.Catalog
/-! 89b:6. The first flag marks the exile decreed to Abraham’s descendants and the second Jacob’s merit. By the decree alone he should have gone down in iron chains. His merit caused him to be drawn with cords of love instead. -/
namespace Talmud.JacobDrawnWithCordsOfLove
open Catalog

def words : List String := ["א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "ראוי", "היה", "יעקב", "אבינו", "לירד", "למצרים", "בשלשלאות", "של", "ברזל", "אלא", "שזכותו", "גרמה", "לו", "דכתיב", "(הושע", "יא,", "ד)", "בחבלי", "אדם", "אמשכם", "בעבותות", "אהבה", "ואהיה", "להם", "כמרימי", "עול", "על", "לחיהם", "ואט", "אליו", "אוכיל:"]

abbrev ironChains (destinedExile merit : Bool) := destinedExile && !merit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «jacob» then decide ((words.drop 8).take 2 = ["יעקב", "אבינו"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 6).take 9 = ["ראוי", "היה", "יעקב", "אבינו", "לירד", "למצרים", "בשלשלאות", "של", "ברזל"]) ∧
    (ironChains true false = true ∧ ironChains false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 15).take 4 = ["אלא", "שזכותו", "גרמה", "לו"]) ∧
    (ironChains d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.JacobDrawnWithCordsOfLove
