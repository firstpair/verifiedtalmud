import VerifiedTalmud.Catalog
/-! 35a:2–5. Treat the coin as displacing its own volume of flour in a fixed measure. For a coin that fits, the difference between a full measure and the flour used is exactly the volume of the coin. In the stated displacement model a positive saving occurs even with no proceeds from the coin if the coin takes up space in a nonempty measure. The result concerns volume and does not infer intent. -/
namespace Talmud.YehudahAndTheSpaceOccupiedByTheDinar
open Catalog

def paragraph2 : List String := ["נמנעו", "מלהשביעה:", "מ\"ט", "אילימא", "משום", "דרב", "כהנא", "דאמר", "רב", "כהנא", "ואמרי", "לה", "אמר", "רב", "יהודה", "אמר", "רב", "מעשה", "באדם", "אחד", "בשני", "בצורת", "שהפקיד", "דינר", "זהב", "אצל", "אלמנה", "והניחתו", "בכד", "של", "קמח", "ואפאתו", "בפת", "ונתנתו", "לעני"]
def paragraph3 : List String := ["לימים", "בא", "בעל", "הדינר", "ואמר", "לה", "הבי", "לי", "דינרי", "אמרה", "ליה", "יהנה", "סם", "המות", "באחד", "מבניה", "של", "אותה", "אשה", "אם", "נהניתי", "מדינרך", "כלום", "אמרו", "לא", "היו", "ימים", "מועטין", "עד", "שמת", "אחד", "מבניה", "וכששמעו", "חכמים", "בדבר", "אמרו", "מה", "מי", "שנשבע", "באמת", "כך", "הנשבע", "על", "שקר", "על", "אחת", "כמה", "וכמה"]
def paragraph4 : List String := ["מאי", "טעמא", "איענשה", "דאישתרשי", "לה", "מקום", "דינר"]
def paragraph5 : List String := ["ומאי", "מי", "שנשבע", "באמת", "כמי", "שנשבע", "באמת"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
def flour (capacity coin : Nat) := capacity-coin

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 15).take 3 = ["אמר", "רב", "מעשה"]) else
  false

theorem textualCase (d c : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 27).take 4 = ["והניחתו", "בכד", "של", "קמח"] ∧
     (words.drop 86).take 4 = ["דאישתרשי", "לה", "מקום", "דינר"]) ∧
    (d ≤ c → c-flour c d = d) := by
  refine ⟨by decide, ?_⟩
  unfold flour
  omega

theorem consequence (c d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 54).take 4 = ["אם", "נהניתי", "מדינרך", "כלום"] ∧
     (words.drop 94).take 3 = ["כמי", "שנשבע", "באמת"] ∧
     (words.drop 86).take 4 = ["דאישתרשי", "לה", "מקום", "דינר"]) ∧
    (0 < c-flour c d ↔ 0 < c ∧ 0 < d) := by
  refine ⟨by decide, ?_⟩
  unfold flour
  omega

end Talmud.YehudahAndTheSpaceOccupiedByTheDinar
