import VerifiedTalmud.Catalog
/-! 16b:1–2. Use discrete instants with the target strictly after the origin. The narrative of Job contrasts an exact arrival with a moment early or late. This models its timing premise. The hind repeats the timing argument and the play on Iyov and oyev. Compare the two exactness conditions without asserting that these events actually coincide. -/
namespace Talmud.TheEagleAndTheHindInTheAnswerToJob
open Catalog

def paragraph1 : List String := ["ללדת", "עולה", "לראש", "ההר", "כדי", "שיפול", "ממנה", "וימות", "ואני", "מזמין", "לה", "נשר", "שמקבלו", "בכנפיו", "ומניחו", "לפניה", "ואלמלי", "מקדים", "רגע", "אחד", "או", "מתאחר", "רגע", "אחד", "מיד", "מת", "בין", "רגע", "לרגע", "לא", "נתחלף", "לי", "בין", "איוב", "לאויב", "נתחלף", "לי"]
def paragraph2 : List String := ["(איוב", "לט,", "א)", "חולל", "אילות", "תשמור", "אילה", "זו", "רחמה", "צר", "בשעה", "שכורעת", "ללדת", "אני", "מזמין", "לה", "דרקון", "שמכישה", "בבית", "הרחם", "ומתרפה", "ממולדה", "ואלמלי", "מקדים", "רגע", "אחד", "או", "מאחר", "רגע", "אחד", "מיד", "מתה", "בין", "רגע", "לרגע", "לא", "נתחלף", "לי", "בין", "איוב", "לאויב", "נתחלף", "לי"]

def words : List String := paragraph1 ++ paragraph2
abbrev exact1550 (arrival need : Nat) := arrival = need

def inPassage (p : Person) : Bool :=
  if p = «job-of-uz» then decide ((words.drop 33).take 1 = ["איוב"]) else
  if p = «book-of-job» then decide ((words.drop 37).take 1 = ["(איוב"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «job-of-uz» = true ∧
     inPassage «book-of-job» = true ∧
     (words.drop 8).take 6 = ["ואני", "מזמין", "לה", "נשר", "שמקבלו", "בכנפיו"] ∧
     (words.drop 16).take 10 = ["ואלמלי", "מקדים", "רגע", "אחד", "או", "מתאחר", "רגע", "אחד", "מיד", "מת"] ∧
     (words.drop 32).take 5 = ["בין", "איוב", "לאויב", "נתחלף", "לי"]) ∧
    (0 < t → exact1550 t t ∧ ¬ exact1550 (t-1) t ∧ ¬ exact1550 (t+1) t) := by
  refine ⟨by decide, ?_⟩
  unfold exact1550; omega

theorem consequence (a b : Nat) :
    (inPassage «job-of-uz» = true ∧
     inPassage «book-of-job» = true ∧
     (words.drop 43).take 4 = ["אילה", "זו", "רחמה", "צר"] ∧
     (words.drop 59).take 10 = ["ואלמלי", "מקדים", "רגע", "אחד", "או", "מאחר", "רגע", "אחד", "מיד", "מתה"] ∧
     (words.drop 75).take 5 = ["בין", "איוב", "לאויב", "נתחלף", "לי"]) ∧
    ((∃ t, exact1550 t a ∧ exact1550 t b) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold exact1550; simp

end Talmud.TheEagleAndTheHindInTheAnswerToJob
