import VerifiedTalmud.Catalog
/-! 69a:10–11. Rabbi Ḥiyya bar Abba says in Rabbi Yoḥanan’s name that not only a reed cluster of a beit rova but a bed with its own name is not sold; Rav Pappa defines the name as “so-and-so’s roses”. The first flag marks plaster, the second attachment to the ground. Plastered, it is not sold, even though it is attached. -/
namespace Talmud.SpiceBedWithItsOwnName
open Catalog

def paragraph10 : List String := ["ולא", "את", "חיצת", "הקנים", "שהיא", "בית", "רובע:", "ואע\"ג", "דקטיני", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "לא", "חיצת", "הקנים", "בלבד", "אלא", "אפילו", "ערוגה", "קטנה", "של", "בשמים", "ויש", "לה", "שם", "בפני", "עצמה", "אינה", "נמכרת", "עמה", "אמר", "רב", "פפא", "והוא", "דקרו", "לה", "וורדא", "דפלניא:"]
def paragraph11 : List String := ["ולא", "השומירה", "העשויה", "בטיט:", "ואע\"ג", "דמחברא", "בארעא:", "(ולא", "את", "חרוב", "המורכב", "ולא", "סדן", "השקמה:", "ואע\"ג", "דקטיני:)"]

def words : List String := paragraph10 ++ paragraph11
abbrev soldWith (ownName beitRova : Bool) : Bool := !ownName && !beitRova
abbrev watchSold (plastered _attached : Bool) : Bool := !plastered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 10).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  if p = «rav-pappa» then decide ((words.drop 35).take 1 = ["פפא"]) else
  false

theorem textualCase (n r : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 20).take 13 = ["אפילו", "ערוגה", "קטנה", "של", "בשמים", "ויש", "לה", "שם", "בפני", "עצמה", "אינה", "נמכרת", "עמה"]) ∧
    (soldWith n r = true ↔ n = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases r <;> decide

theorem consequence (p a : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 41).take 3 = ["ולא", "השומירה", "העשויה"]) ∧
    (watchSold p a = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.SpiceBedWithItsOwnName
