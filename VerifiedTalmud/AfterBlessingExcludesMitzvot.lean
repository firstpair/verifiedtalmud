import VerifiedTalmud.Catalog
/-! 44b:3–5. The Mishna’s rule runs one way only. Rav Pappa requires a blessing even after water; the Mishna’s exception is then the performance of commandments. Rabbi Yitzḥak, named without a patronymic, is not linked. -/
namespace Talmud.AfterBlessingExcludesMitzvot
open Catalog

def paragraph3 : List String := ["א\"ר", "אשי", "אנא", "זמנא", "דכי", "מדכרנ'", "עבידנא", "ככולהו"]
def paragraph4 : List String := ["תנן", "כל", "שטעון", "ברכה", "לאחריו", "טעון", "ברכה", "לפניו", "ויש", "שטעון", "ברכה", "לפניו", "ואין", "טעון", "ברכה", "לאחריו", "בשלמא", "לרב", "יצחק", "בר", "אבדימי", "לאפוקי", "ירקא", "לר'", "יצחק", "לאפוקי", "מיא", "אלא", "לרב", "פפא", "לאפוקי", "מאי"]
def paragraph5 : List String := ["לאפוקי", "מצות"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev consistent (blessedBefore blessedAfter : Bool) := blessedBefore || !blessedAfter
abbrev blessedAfterwards (isMitzva inclusiveView : Bool) := inclusiveView && !isMitzva

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 1 = ["אשי"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 26).take 3 = ["יצחק", "בר", "אבדימי"]) else
  if p = «rav-pappa» then decide ((words.drop 36).take 2 = ["לרב", "פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 9).take 7 = ["כל", "שטעון", "ברכה", "לאחריו", "טעון", "ברכה", "לפניו"]) ∧
    (consistent false a = !a ∧ consistent true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 40).take 2 = ["לאפוקי", "מצות"]) ∧
    (blessedAfterwards true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AfterBlessingExcludesMitzvot
