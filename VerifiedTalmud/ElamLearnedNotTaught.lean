import VerifiedTalmud.Catalog
/-! 49b:8–9. Ten measures. Elam learned but did not teach. -/
namespace Talmud.ElamLearnedNotTaught
open Catalog

def paragraph8 : List String := ["איני", "והאמר", "מר", "סימן", "לגסות", "עניות", "ועניות", "בבבל", "הוא", "דאיכא", "מאי", "עניות", "עניות", "דתורה", "דכתיב", "(שיר", "השירים", "ח,", "ח)", "אחות", "לנו", "קטנה", "ושדים", "אין", "לה", "וא\"ר", "יוחנן", "זו", "עילם", "שזכתה", "ללמוד", "ולא", "זכתה", "ללמד"]
def paragraph9 : List String := ["עשרה", "קבים", "גבורה", "ירדו", "לעולם", "תשעה", "נטלו", "פרסיים", "וכו'", "עשרה", "קבים", "כנים", "ירדו", "לעולם", "תשעה", "נטלה", "מדי", "כו'", "עשרה", "קבים", "כשפים", "ירדו", "לעולם", "תשעה", "נטלה", "מצרים", "כו'", "עשרה", "קבים", "נגעים", "ירדו", "לעולם", "ט'", "נטלו", "חזירים", "כו'", "י'", "קבים", "זנות", "ירדו", "לעולם", "תשעה", "נטלה", "ערביא", "כו'"]

def words : List String := paragraph8 ++ paragraph9
abbrev measures3811 : Nat := 10

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 2 = ["וא\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 5 = ["עשרה", "קבים", "גבורה", "ירדו", "לעולם"]) ∧
    (measures3811 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 7 = ["זו", "עילם", "שזכתה", "ללמוד", "ולא", "זכתה", "ללמד"]) ∧
    (measures3811 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElamLearnedNotTaught
