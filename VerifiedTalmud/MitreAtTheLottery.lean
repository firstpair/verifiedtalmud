import VerifiedTalmud.Catalog
/-! 25a:4–5. Rav Sheshet’s proof assumes there is no mitre in ordinary dress; the reply is that there is. The teaching, of Rav Yehuda or of Rav Shmuel bar Yehuda, allows it for an individual’s service only. -/
namespace Talmud.MitreAtTheLottery
open Catalog

def paragraph4 : List String := ["אמר", "רב", "ששת", "מנא", "אמינא", "לה", "דתניא", "לשכת", "הגזית", "כמין", "בסילקי", "גדולה", "היתה", "פייס", "במזרחה", "וזקן", "יושב", "במערבה", "והכהנים", "מוקפין", "ועומדין", "כמין", "בכוליאר", "והממונה", "בא", "ונוטל", "מצנפת", "מראשו", "של", "אחד", "מהן", "ויודעין", "שממנו", "פייס", "מתחיל", "ואי", "סלקא", "דעתך", "בבגדי", "חול", "מצנפת", "בבגדי", "חול", "מי", "איכא"]
def paragraph5 : List String := ["אין", "כדתני", "רב", "יהודה", "ואיתימא", "רב", "שמואל", "בר", "יהודה", "כהן", "שעשתה", "לו", "אמו", "כתונת", "עובד", "בה", "עבודת", "יחיד"]

def words : List String := paragraph4 ++ paragraph5
abbrev provesSacred (mitreTaken ordinaryMitreExists : Bool) := mitreTaken && !ordinaryMitreExists
abbrev mayServe (madeByMother communal : Bool) := !(madeByMother && communal)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 2 = ["רב", "ששת"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 47).take 3 = ["רב", "יהודה", "ואיתימא"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 51).take 3 = ["שמואל", "בר", "יהודה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 25).take 6 = ["ונוטל", "מצנפת", "מראשו", "של", "אחד", "מהן"] ∧
     (words.drop 40).take 5 = ["מצנפת", "בבגדי", "חול", "מי", "איכא"]) ∧
    (provesSacred true o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 54).take 9 = ["כהן", "שעשתה", "לו", "אמו", "כתונת", "עובד", "בה", "עבודת", "יחיד"]) ∧
    (mayServe true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MitreAtTheLottery
