import VerifiedTalmud.Catalog
/-! 112b:1–2. A true flag means standing in the sun. Each move goes from sun to shade or back. Shmuel’s comment cites the verse about a remaining tenth. Take n as ten equal parts. -/
namespace Talmud.RefiningAfterRefining
open Catalog

def paragraph1 : List String := ["קיימי", "משמשא", "לטולא", "ומטולא", "לשמשא", "ר'", "חייא", "בר", "גמדא", "מיגנדר", "בעפרה", "שנאמר", "(תהלים", "קב,", "טו)", "כי", "רצו", "עבדיך", "את", "אבניה", "ואת", "עפרה", "יחוננו"]
def paragraph2 : List String := ["אמר", "רבי", "זירא", "אמר", "רבי", "ירמיה", "בר", "אבא", "דור", "שבן", "דוד", "בא", "קטיגוריא", "בתלמידי", "חכמים", "כי", "אמריתה", "קמיה", "דשמואל", "אמר", "צירוף", "אחר", "צירוף", "שנאמר", "(ישעיהו", "ו,", "יג)", "ועוד", "בה", "עשיריה", "ושבה", "והיתה", "לבער", "תני", "רב", "יוסף", "בזוזי", "ובזוזי", "דבזוזי"]

def words : List String := paragraph1 ++ paragraph2
abbrev shift (inSun : Bool) := !inSun

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hiyya-b-gamda» then decide ((words.drop 6).take 3 = ["חייא", "בר", "גמדא"]) else
  if p = «rav-zera» then decide ((words.drop 25).take 1 = ["זירא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 28).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 41).take 1 = ["דשמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 58).take 1 = ["יוסף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 5 = ["קיימי", "משמשא", "לטולא", "ומטולא", "לשמשא"]) ∧
    (shift (shift s) = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n t : Nat) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 43).take 3 = ["צירוף", "אחר", "צירוף"] ∧
     (words.drop 50).take 3 = ["ועוד", "בה", "עשיריה"]) ∧
    (n = 10*t → n - 9*t = t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RefiningAfterRefining
