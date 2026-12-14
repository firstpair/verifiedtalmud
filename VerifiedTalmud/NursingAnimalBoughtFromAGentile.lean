import VerifiedTalmud.Catalog
/-! 24a:4–5. The first flag chooses Rabban Shimon ben Gamliel’s view, the second that the animal is nursing. The first tanna treats the next offspring as an uncertain firstborn, since an animal may nurse without having given birth. The matter stands in its presumptive status: a nursing animal has given birth, and he likewise is not concerned that offspring went to other mothers in the flock. He is taken as the second Rabban Shimon ben Gamliel, of the Mishnah. -/
namespace Talmud.NursingAnimalBoughtFromAGentile
open Catalog

def paragraph4 : List String := ["מאי", "ברייתא", "דתניא", "הלוקח", "בהמה", "מניקה", "מן", "העובד", "כוכבים", "הבא", "אחריו", "בכור", "מספק", "מפני", "שמרחמת", "אע\"פ", "שאינה", "יולדת", "רשב\"ג", "אומר", "דבר", "בחזקתו"]
def paragraph5 : List String := ["וכן", "היה", "רשב\"ג", "אומר", "הנכנס", "לתוך", "עדרו", "בלילה", "וראה", "כעשר", "כחמש", "עשרה", "מבכירות", "ושאינן", "מבכירות", "יולדות", "למחר", "השכים", "ומצא", "זכרים", "תלויות", "בשאין", "מבכירות", "ונקבות", "תלויות", "במבכירות", "אינו", "חושש", "שמא", "בנה", "של", "זו", "בא", "לו", "אצל", "זו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev certainlyNotFirstborn (rsbgView nursing : Bool) := rsbgView && nursing

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 18).take 3 = ["רשב\"ג", "אומר", "דבר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 9).take 4 = ["הבא", "אחריו", "בכור", "מספק"]) ∧
    (certainlyNotFirstborn false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 48).take 8 = ["אינו", "חושש", "שמא", "בנה", "של", "זו", "בא", "לו"]) ∧
    (certainlyNotFirstborn true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NursingAnimalBoughtFromAGentile
