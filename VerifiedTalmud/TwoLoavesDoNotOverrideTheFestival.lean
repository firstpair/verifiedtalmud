import VerifiedTalmud.Catalog
/-! 100b:6–7. The flags record that the offerings are fit by Torah law and that the Rabbis decreed against them. They are an obligation of the day, yet their baking does not override the Festival, so it is not fit by Torah law. -/
namespace Talmud.TwoLoavesDoNotOverrideTheFestival
open Catalog

def paragraph6 : List String := ["גמ׳", "אמר", "רבינא", "לדברי", "האומר", "נדרים", "ונדבות", "אין", "קריבין", "ביום", "טוב", "לא", "תימא", "מדאורייתא", "מיחזא", "חזו", "ורבנן", "הוא", "דגזרו", "שלא", "ישהא", "אלא", "מדאורייתא", "נמי", "לא", "חזו"]
def paragraph7 : List String := ["דהא", "שתי", "הלחם", "דחובת", "היום", "הוא", "וליכא", "למימר", "שמא", "ישהא", "וקתני", "אינו", "דוחה", "לא", "את", "השבת", "ולא", "את", "יום", "טוב:"]

def words : List String := paragraph6 ++ paragraph7
abbrev rabbinicOnly (biblicallyFit decree : Bool) := biblicallyFit && decree
abbrev overridesFestival (obligationOfDay biblicallyFit : Bool) := obligationOfDay && biblicallyFit

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 3 = ["אמר", "רבינא", "לדברי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 11).take 8 = ["לא", "תימא", "מדאורייתא", "מיחזא", "חזו", "ורבנן", "הוא", "דגזרו"]) ∧
    (rabbinicOnly false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 26).take 6 = ["דהא", "שתי", "הלחם", "דחובת", "היום", "הוא"]) ∧
    (overridesFestival true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoLoavesDoNotOverrideTheFestival
