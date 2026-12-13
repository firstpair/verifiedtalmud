import VerifiedTalmud.Catalog
/-! 31b:12. Rehoboam son of Solomon supplies the mnemonic in Shimon ben Elazar’s teaching. -/
namespace Talmud.AdviceReversal
open Catalog

def passage : List String := ["תניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "אם", "יאמרו", "לך", "זקנים", "סתור", "וילדים", "בנה", "סתור", "ואל", "תבנה", "מפני", "שסתירת", "זקנים", "בנין", "ובנין", "נערים", "סתירה", "וסימן", "לדבר", "(מלכים", "א", "יב,", "כא)", "רחבעם", "בן", "שלמה"]

inductive Action where | build | demolish deriving DecidableEq
def consequence : Action → Action
  | .build => .demolish
  | .demolish => .build
def advice (p : Person) (elders : Bool) : Option Action :=
  if p = «rabbi-shimon-b-elazar» then some (if elders then .demolish else .build) else none
def mnemonic : List String → Option (Person × Person)
  | ["רחבעם","בן","שלמה"] => some («rehoboam»,«king-solomon»)
  | _ => none
theorem link : mnemonic (passage.drop 29) = some («rehoboam»,«king-solomon») ∧
    passage.take 6 = ["תניא","רבי","שמעון","בן","אלעזר","אומר"] ∧
    advice «rabbi-shimon-b-elazar» true = some .demolish := by decide
theorem reversal (e : Bool) : (advice «rabbi-shimon-b-elazar» e).map consequence = advice «rabbi-shimon-b-elazar» (!e) := by
  cases e <;> decide
theorem choose (e : Bool) : (advice «rabbi-shimon-b-elazar» e).map consequence = some .build ↔ e = true := by
  cases e <;> decide

end Talmud.AdviceReversal
