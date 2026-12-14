import VerifiedTalmud.Catalog
/-! 8a:5–7. The baraita supports Ḥizkiya. The flags mark the first day, the first meal, and Beit Shammai’s view: Beit Shammai require non-sacred funds on the whole first day, Beit Hillel only for the first meal. He may come to tithe on the festival, and tithing is impossible then because the tenth animal is marked with red dye. The first flag marks the festival, the second that tithing requires the marking. -/
namespace Talmud.FirstDayFromNonSacredFunds
open Catalog

def paragraph5 : List String := ["תניא", "כוותיה", "דחזקיה", "מסת", "מלמד", "שאדם", "מביא", "חובתו", "מן", "החולין", "בית", "שמאי", "אומרים", "יום", "ראשון", "מן", "החולין", "מכאן", "ואילך", "מן", "המעשר", "ובית", "הלל", "אומרים", "אכילה", "ראשונה", "מן", "החולין", "מכאן", "ואילך", "מן", "המעשר"]
def paragraph6 : List String := ["ושאר", "כל", "ימות", "הפסח", "אדם", "יוצא", "ידי", "חובתו", "במעשר", "בהמה", "ביום", "טוב", "מ\"ט", "לא"]
def paragraph7 : List String := ["אמר", "רב", "אשי", "דלמא", "אתי", "לעשורי", "ביו\"ט", "ואי", "אפשר", "לעשר", "ביום", "טוב", "משום", "סקרתא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev fromNonSacred (firstDay firstMeal shammai : Bool) : Bool := if shammai then firstDay else firstMeal
abbrev mayTithe (festival marking : Bool) : Bool := !(festival && marking)

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 2).take 1 = ["דחזקיה"]) else
  if p = «rav-ashi» then decide ((words.drop 46).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (d m : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 7 = ["בית", "שמאי", "אומרים", "יום", "ראשון", "מן", "החולין"]) ∧
    (fromNonSacred d m true = d ∧ fromNonSacred d m false = m) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 53).take 7 = ["ואי", "אפשר", "לעשר", "ביום", "טוב", "משום", "סקרתא"]) ∧
    (mayTithe true true = false ∧ mayTithe false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FirstDayFromNonSacredFunds
