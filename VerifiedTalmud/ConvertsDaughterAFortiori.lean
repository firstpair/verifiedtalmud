import VerifiedTalmud.Catalog
/-! 78a:10–11. The first flag says the lesser case, a ḥalal from a fit drop, has an unfit daughter; the second that the convert comes from an unfit drop. Both hold, so the convert’s daughter is unfit a fortiori. The objection names a distinguishing feature; the High Priest with a widow, not formed through transgression yet with an unfit daughter, is a counterexample. An objection with a counterexample does not stand. -/
namespace Talmud.ConvertsDaughterAFortiori
open Catalog

def paragraph10 : List String := ["רבי", "יהודה", "אומר", "בת", "גר", "זכר", "כבת", "חלל", "תניא", "רבי", "יהודה", "אומר", "בת", "גר", "זכר", "כבת", "חלל", "זכר", "והדין", "נותן", "מה", "חלל", "שבא", "מטפה", "כשרה", "בתו", "פסולה", "גר", "שבא", "מטפה", "פסולה", "אינו", "דין", "שבתו", "פסולה"]
def paragraph11 : List String := ["מה", "לחלל", "שכן", "יצירתו", "בעבירה", "כהן", "גדול", "באלמנה", "יוכיח", "שאין", "יצירתו", "בעבירה", "בתו", "פסולה"]

def words : List String := paragraph10 ++ paragraph11
abbrev aFortiori (lesserUnfit greaterFlaw : Bool) : Bool := lesserUnfit && greaterFlaw
abbrev objectionStands (distinguishing counterexample : Bool) : Bool := distinguishing && !counterexample

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 4 = ["תניא", "רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 15 = ["מה", "חלל", "שבא", "מטפה", "כשרה", "בתו", "פסולה", "גר", "שבא", "מטפה", "פסולה", "אינו", "דין", "שבתו", "פסולה"]) ∧
    (aFortiori true true = true ∧ aFortiori false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 37).take 7 = ["שכן", "יצירתו", "בעבירה", "כהן", "גדול", "באלמנה", "יוכיח"]) ∧
    (objectionStands d true = false ∧ objectionStands true false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ConvertsDaughterAFortiori
