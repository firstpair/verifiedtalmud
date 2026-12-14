import VerifiedTalmud.Catalog
/-! 49b:6–8. A true flag marks the donkey, a false flag the dog. Each side names two acts and the absence of shame. -/
namespace Talmud.AkivaBiteAndLion
open Catalog

def paragraph6 : List String := ["אמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "רבי", "יוחנן", "עם", "הארץ", "מותר", "לקורעו", "כדג", "אמר", "רבי", "שמואל", "בר", "יצחק", "ומגבו:"]
def paragraph7 : List String := ["תניא", "אמר", "רבי", "עקיבא", "כשהייתי", "עם", "הארץ", "אמרתי", "מי", "יתן", "לי", "תלמיד", "חכם", "ואנשכנו", "כחמור", "אמרו", "לו", "תלמידיו", "רבי", "אמור", "ככלב", "אמר", "להן", "זה", "נושך", "ושובר", "עצם", "וזה", "נושך", "ואינו", "שובר", "עצם:"]
def paragraph8 : List String := ["תניא", "היה", "רבי", "מאיר", "אומר", "כל", "המשיא", "בתו", "לעם", "הארץ", "כאילו", "כופתה", "ומניחה", "לפני", "ארי", "מה", "ארי", "דורס", "ואוכל", "ואין", "לו", "בושת", "פנים", "אף", "עם", "הארץ", "מכה", "ובועל", "ואין", "לו", "בושת", "פנים:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev breaksBone (donkey : Bool) := donkey

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 2).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 15).take 3 = ["שמואל", "בר", "יצחק"]) else
  if p = «rabbi-akiva» then decide ((words.drop 21).take 2 = ["רבי", "עקיבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 53).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 42).take 9 = ["זה", "נושך", "ושובר", "עצם", "וזה", "נושך", "ואינו", "שובר", "עצם:"]) ∧
    (breaksBone a ≠ breaksBone b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (l m : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 68).take 6 = ["דורס", "ואוכל", "ואין", "לו", "בושת", "פנים"] ∧
     (words.drop 77).take 6 = ["מכה", "ובועל", "ואין", "לו", "בושת", "פנים:"]) ∧
    (l = 3 → m = 3 → l = m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AkivaBiteAndLion
