import VerifiedTalmud.Catalog
/-! 58a:9–10. The first flag marks that the liquid seeps through, the second that the liquid is thin. One side holds that since the blood seeps through, the bast does not interpose; for a thin liquid that is the model’s answer. The flags are as before. Rav Ḥisda cites the sponge in the purification water; Rami bar Ḥama answers that water is thin and seeps, while blood is thick, so the case of blood stays open. -/
namespace Talmud.BastInTheBowlAndThinWater
open Catalog

def paragraph9 : List String := ["בעא", "מיניה", "רמי", "בר", "חמא", "מרב", "חסדא", "הניח", "סיב", "בתוך", "המזרק", "וקבל", "בו", "את", "הדם", "מהו", "מין", "בשאינו", "מינו", "חוצץ", "או", "אינו", "חוצץ", "כיון", "דמחלחל", "לא", "חייץ", "או", "דילמא", "לא", "שנא"]
def paragraph10 : List String := ["אמר", "ליה", "תנינא", "זולף", "והולך", "עד", "שמגיע", "לספוג", "שאני", "מיא", "דקלישי"]

def words : List String := paragraph9 ++ paragraph10
abbrev interposes (seeps thin : Bool) : Bool := !(seeps && thin)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 2).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["מרב", "חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 23).take 4 = ["כיון", "דמחלחל", "לא", "חייץ"]) ∧
    (interposes s true = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 39).take 3 = ["שאני", "מיא", "דקלישי"]) ∧
    (interposes true t = !t ∧ interposes false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BastInTheBowlAndThinWater
