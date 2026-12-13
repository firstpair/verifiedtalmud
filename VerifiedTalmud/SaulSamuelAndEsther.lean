import VerifiedTalmud.Catalog
/-! 13b:6. The report about the unspoken royal message fixes Samuel as the source, Saul as the ancestor and Esther as the descendant. Swapping the two roles in the line of descent is incompatible with that same report. Under a generation numbering increasing down the family line, any further descendant of Esther is at least two generations below Saul. The result uses no assumed number of generations between Saul and Esther. -/
namespace Talmud.SaulSamuelAndEsther
open Catalog

def words : List String := ["ומה", "צניעות", "היתה", "בשאול", "דכתיב", "(שמואל", "א", "י,", "טז)", "ואת", "דבר", "המלוכה", "לא", "הגיד", "לו", "אשר", "אמר", "שמואל", "זכה", "ויצאת", "ממנו", "אסתר", "ואמר", "רבי", "אלעזר", "כשהקב\"ה", "פוסק", "גדולה", "לאדם", "פוסק", "לבניו", "ולבני", "בניו", "עד", "סוף", "כל", "הדורות", "שנאמר", "(איוב", "לו,", "ז)", "ויושיבם", "לנצח", "ויגבהו", "(וגו')", "ואם", "הגיס", "דעתו", "הקב\"ה", "משפילו", "שנאמר", "(איוב", "לו,", "ח)", "ואם", "אסורים", "בזקים", "וגו'"]

def report (speaker ancestor descendant : Person) := speaker = «samuel-(prophet)» ∧ ancestor = «king-saul» ∧ descendant = «esther»
def descends (gen : Person → Nat) (a b : Person) := gen a < gen b

def inPassage (p : Person) : Bool :=
  if p = «king-saul» then decide ((words.drop 3).take 1 = ["בשאול"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 17).take 1 = ["שמואל"]) else
  if p = «esther» then decide ((words.drop 21).take 1 = ["אסתר"]) else
  false

theorem textualCase (speaker a b : Person) :
    (inPassage «king-saul» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «esther» = true ∧
     (words.drop 9).take 9 = ["ואת", "דבר", "המלוכה", "לא", "הגיד", "לו", "אשר", "אמר", "שמואל"] ∧
     (words.drop 18).take 4 = ["זכה", "ויצאת", "ממנו", "אסתר"]) ∧
    (report speaker a b → speaker = «samuel-(prophet)» ∧ ¬ report speaker b a) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨rfl, fun h => (by decide : «esther» ≠ «king-saul») h.2.1⟩

theorem consequence (gen : Person → Nat) (speaker a b c : Person) :
    (inPassage «king-saul» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «esther» = true ∧
     (words.drop 30).take 7 = ["לבניו", "ולבני", "בניו", "עד", "סוף", "כל", "הדורות"]) ∧
    (report speaker a b → descends gen a b → descends gen b c → gen «king-saul» + 2 ≤ gen c ∧ ¬ descends gen c «esther») := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  unfold descends
  omega

end Talmud.SaulSamuelAndEsther
