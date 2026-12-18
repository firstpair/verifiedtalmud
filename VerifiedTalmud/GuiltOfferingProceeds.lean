import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12a:14. DISPUTE The owner died or gained atonement elsewhere. Separate the sale from the later use of proceeds. -/
namespace Talmud.GuiltOfferingProceeds
open Catalog

inductive Outcome where | death | communal | individual deriving DecidableEq
def result (p : Option Person) : Outcome :=
  if p = some «rabbi-eliezer-b-hyrcanus» then .death else if p = some «rabbi-yehoshua-b-hananyah» then .individual else .communal

def attribution14 : List String := ["אמר", "רבינא", "אף", "אנן", "נמי", "תנינא", "אשם", "שמתו", "בעליו", "או", "שנתכפרו", "בעליו", "ירעה", "עד", "שיסתאב", "וימכר", "ויפלו", "דמיו", "לנדבה", "רבי", "אליעזר", "אומר", "ימות", "רבי", "יהושע", "אומר", "יביא", "בדמיו", "עולה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution14.drop 19).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem sale :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (result none ≠ .death ∧ result (some «rabbi-yehoshua-b-hananyah») ≠ .death ∧ result none ≠ result (some «rabbi-yehoshua-b-hananyah»)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem distinguish :
    [result none,result (some «rabbi-eliezer-b-hyrcanus»),result (some «rabbi-yehoshua-b-hananyah»)].Nodup := by decide

end Talmud.GuiltOfferingProceeds
