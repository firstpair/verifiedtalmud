import VerifiedTalmud.Catalog
/-! 29b:3. The firstborn does not test whether delay frustrates atonement. The narrow proposal distinguishes it from an atoning sacrifice only after a delay. Compare extending validity to atoning offerings with granting it only for the firstborn. A possible fault of the person who delayed is a separate matter. -/
namespace Talmud.TheLateFirstbornAndTheVow
open Catalog

def words : List String := ["איצטריך", "סלקא", "דעתך", "אמינא", "הני", "מילי", "בכור", "דלאו", "בר", "הרצאה", "הוא", "אבל", "קדשים", "דבני", "הרצאה", "נינהו", "אימא", "לא", "לירצו", "קמ\"ל"]
def context29ap14 : List String := ["ובן", "עזאי", "אותו", "בלא", "ירצה", "ואין", "מאחר", "נדרו", "בלא", "ירצה", "מהכא", "נפקא", "מדאחרים", "נפקא", "דתניא", "אחרים", "אומרים", "יכול", "יהא", "בכור", "שעיברה", "שנתו"]
def context29bp2 : List String := ["ת\"ל", "(דברים", "יד,", "כג)", "ואכלת", "לפני", "ה'", "אלהיך", "מעשר", "דגנך", "וגו'", "מקיש", "בכור", "למעשר", "מה", "מעשר", "אינו", "נפסל", "משנה", "לחבירתה", "אף", "בכור", "אינו", "נפסל", "משנה", "לחבירתה"]
def context29bp4 : List String := ["ואכתי", "מהתם", "נפקא", "(דברים", "כג,", "כב)", "והיה", "בך", "חטא", "ולא", "בקרבנך", "חטא"]


def losesAcceptance (atoning late extendRule : Bool) := atoning && late && !extendRule

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((context29ap14.drop 0).take 2 = ["ובן", "עזאי"]) else
  false

theorem specialCase (late : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (context29ap14.drop 5).take 5 = ["ואין", "מאחר", "נדרו", "בלא", "ירצה"] ∧
     (context29bp2.drop 20).take 6 = ["אף", "בכור", "אינו", "נפסל", "משנה", "לחבירתה"] ∧
     (words.drop 6).take 5 = ["בכור", "דלאו", "בר", "הרצאה", "הוא"]) ∧
    (losesAcceptance true late false ≠ losesAcceptance false late false ↔ late = true) := by
  refine ⟨by decide, ?_⟩
  cases late <;> decide

theorem obligationAndOffering (a l : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (context29bp4.drop 7).take 5 = ["בך", "חטא", "ולא", "בקרבנך", "חטא"] ∧
     (words.drop 12).take 8 = ["קדשים", "דבני", "הרצאה", "נינהו", "אימא", "לא", "לירצו", "קמ\"ל"]) ∧
    (losesAcceptance a l true ≠ losesAcceptance a l false ↔ a = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

end Talmud.TheLateFirstbornAndTheVow
