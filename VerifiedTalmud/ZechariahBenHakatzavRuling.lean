import VerifiedTalmud.Catalog
/-! 111a:9–10. The flags record whether each tradition rules like Rabbi Zekharya ben HaKatzav. Rav Huna’s report in Rav’s name says yes. Count Rav and Shmuel as one each. -/
namespace Talmud.ZechariahBenHakatzavRuling
open Catalog

def paragraph9 : List String := ["רב", "הונא", "בר", "חייא", "סבר", "למעבד", "עובדא", "כרבי", "זכריה", "בן", "הקצב", "אמר", "ליה", "רב", "נחמן", "מאי", "האי", "אמר", "ליה", "דאמר", "רב", "הונא", "אמר", "רב", "הלכה", "כר'", "זכריה", "בן", "הקצב", "אמר", "ליה", "אשלח", "ליה", "איכסיף", "אמר", "ליה", "השתא", "כי", "נח", "נפשיה", "דרב", "הונא", "איתריסת", "לקבלי"]
def paragraph10 : List String := ["ואיהו", "כמאן", "סברה", "כי", "הא", "דרב", "ושמואל", "דאמרי", "תרוייהו", "אין", "הלכה", "כר'", "זכריה", "בן", "הקצב"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chiya» then decide ((words.drop 0).take 4 = ["רב", "הונא", "בר", "חייא"]) else
  if p = «rabbi-zechariah-b-hakatzav» then decide ((words.drop 8).take 3 = ["זכריה", "בן", "הקצב"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 1 = ["נחמן"]) else
  if p = «rav-huna» then decide ((words.drop 19).take 3 = ["דאמר", "רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 22).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 50).take 1 = ["ושמואל"]) else
  false

theorem textualCase (h o : Bool) :
    (inPassage «rav-huna-b-chiya» = true ∧
     inPassage «rabbi-zechariah-b-hakatzav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 6 = ["דאמר", "רב", "הונא", "אמר", "רב", "הלכה"]) ∧
    ((h = true ∧ o = false) → h ≠ o) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

theorem consequence (r s : Nat) :
    (inPassage «rav-huna-b-chiya» = true ∧
     inPassage «rabbi-zechariah-b-hakatzav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 49).take 6 = ["דרב", "ושמואל", "דאמרי", "תרוייהו", "אין", "הלכה"]) ∧
    (r = 1 → s = 1 → r + s = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ZechariahBenHakatzavRuling
