import VerifiedTalmud.Catalog
/-! 41b:7–9. A large bed in the rainy season and a small one in summer. Rabbi Meir forbids both sizes. Rabbi Yosei bar Ḥanina explains the dish that returns. Close together all forbid it. At a distance Rabbi Meir decrees because of closeness and the Rabbis do not. -/
namespace Talmud.BedBathAndTheSameRow
open Catalog

def paragraph7 : List String := ["גמ׳", "תניא", "לא", "ירחץ", "עמו", "באמבטי", "ולא", "ישן", "עמו", "במטה", "בין", "גדולה", "בין", "קטנה", "דברי", "רבי", "מאיר", "רבי", "יהודה", "אומר", "גדולה", "בימות", "הגשמים", "וקטנה", "בימות", "החמה", "מותר", "רוחץ", "עמו", "באמבטי", "גדולה", "ומזיע", "עמו", "בקטנה", "אבל", "מיסב", "עמו", "על", "המטה", "ואוכל", "עמו", "על", "השולחן", "אבל", "לא", "מן", "התמחוי", "אבל", "אוכל", "הוא", "מן", "התמחוי", "החוזר", "א\"ר", "יוסי", "בר", "חנינא", "מן", "התמחוי", "החוזר", "לבעה\"ב:"]
def paragraph8 : List String := ["מתני׳", "לא", "יאכל", "עמו", "מן", "האבוס", "שלפני", "הפועלים", "ולא", "יעשה", "עמו", "באומן", "דברי", "רבי", "מאיר", "וחכ\"א", "עושה", "והוא", "ברחוק", "ממנו:"]
def paragraph9 : List String := ["גמ׳", "בקרוב", "לא", "פליגי", "דאסיר", "כי", "פליגי", "ברחוק", "ר\"מ", "סבר", "גזרינן", "רחוק", "משום", "קרוב", "דקא", "מרפי", "לה", "לארעא", "קמיה", "ורבנן", "סברי", "לא", "גזרי':"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev bedAllowed (largeBed rainySeason : Bool) := largeBed == rainySeason
abbrev workTogether (near followsMeir : Bool) := !near && !followsMeir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 54).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (l r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 20).take 6 = ["גדולה", "בימות", "הגשמים", "וקטנה", "בימות", "החמה"]) ∧
    (bedAllowed l r = true ↔ l = r) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 82).take 7 = ["בקרוב", "לא", "פליגי", "דאסיר", "כי", "פליגי", "ברחוק"]) ∧
    (workTogether true m = false ∧ (workTogether false m = true ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BedBathAndTheSameRow
