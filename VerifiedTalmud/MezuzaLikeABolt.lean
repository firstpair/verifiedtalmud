import VerifiedTalmud.Catalog
/-! 33a:5–6. The second flag marks one set like a peg; the other form, like an ankle, is how those in Rabbi’s house were made. Rav Huna’s doorway was the regular entrance; the one Rabbi used was not. -/
namespace Talmud.MezuzaLikeABolt
open Catalog

def paragraph5 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "עשאה", "כמין", "נגר", "פסולה", "איני", "והא", "כי", "אתא", "רב", "יצחק", "בר", "יוסף", "אמר", "כולהו", "מזוזתא", "דבי", "רבי", "כמין", "נגר", "הוו", "עבידן", "וההיא", "פיתחא", "דעייל", "ביה", "רבי", "לבי", "מדרשא", "לא", "הוה", "לה", "מזוזה", "לא", "קשיא", "הא", "דעבידא", "כסיכתא", "הא", "דעבידא", "כאיסתוירא"]
def paragraph6 : List String := ["איני", "והא", "ההוא", "פיתחא", "דהוה", "עייל", "בה", "רב", "הונא", "לבי", "מדרשא", "והויא", "לה", "מזוזה", "ההוא", "רגיל", "הוה", "דאמר", "רב", "יהודה", "אמר", "רב", "במזוזה", "הלך", "אחר", "הרגיל"]

def words : List String := paragraph5 ++ paragraph6
abbrev valid (likeBolt asPeg : Bool) := !(likeBolt && asPeg)
abbrev doorsWithMezuza (regularA regularB : Bool) : Nat := (if regularA then 1 else 0) + (if regularB then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "עשאה"]) else
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 14).take 3 = ["יצחק", "בר", "יוסף"]) else
  if p = «rabi» then decide ((words.drop 20).take 2 = ["דבי", "רבי"]) else
  if p = «rav-huna» then decide ((words.drop 52).take 3 = ["רב", "הונא", "לבי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 39).take 6 = ["הא", "דעבידא", "כסיכתא", "הא", "דעבידא", "כאיסתוירא"]) ∧
    (valid true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 67).take 4 = ["במזוזה", "הלך", "אחר", "הרגיל"]) ∧
    (doorsWithMezuza true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MezuzaLikeABolt
