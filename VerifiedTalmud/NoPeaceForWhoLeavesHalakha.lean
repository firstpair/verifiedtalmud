import VerifiedTalmud.Catalog
/-! 10a:2–3. The first flag marks one who leaves the study of halakha, the second that he turns to Scripture. Rav says even that one has no peace. The first flag marks one who leaves Talmud, the second that he turns to Mishna. Shmuel applies the verse to that case; Rabbi Yoḥanan extends it even to leaving one Talmud for another. -/
namespace Talmud.NoPeaceForWhoLeavesHalakha
open Catalog

def paragraph2 : List String := ["(זכריה", "ח,", "י)", "וליוצא", "ולבא", "אין", "שלום", "אמר", "רב", "כיון", "שיוצא", "אדם", "מדבר", "הלכה", "לדבר", "מקרא", "שוב", "אין", "לו", "שלום"]
def paragraph3 : List String := ["ושמואל", "אמר", "זה", "הפורש", "מתלמוד", "למשנה", "ור'", "יוחנן", "אמר", "אפילו", "מש\"ס", "לש\"ס:"]

def words : List String := paragraph2 ++ paragraph3
abbrev ravLoses (fromHalakha toScripture : Bool) : Bool := fromHalakha && toScripture
abbrev shmuelLoses (fromTalmud toMishna : Bool) : Bool := fromTalmud && toMishna

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 1 = ["יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 7 = ["כיון", "שיוצא", "אדם", "מדבר", "הלכה", "לדבר", "מקרא"]) ∧
    (ravLoses true s = s ∧ ravLoses false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 4 = ["זה", "הפורש", "מתלמוד", "למשנה"]) ∧
    (shmuelLoses t true = t ∧ shmuelLoses t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.NoPeaceForWhoLeavesHalakha
