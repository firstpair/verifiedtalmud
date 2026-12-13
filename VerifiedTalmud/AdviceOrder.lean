import VerifiedTalmud.Catalog
import VerifiedTalmud.AdviceReversal
/-! 40a:7. Compare the order of proposals and the mnemonic with Megillah 31b:12. -/
namespace Talmud.AdviceOrder
open Catalog

def words : List String := ["תניא", "ר\"ש", "בן", "אלעזר", "אומר", "אם", "יאמרו", "לך", "ילדים", "בנה", "וזקנים", "סתור", "שמע", "לזקנים", "ואל", "תשמע", "לילדים", "שבנין", "ילדים", "סתירה", "וסתירת", "זקנים", "בנין", "וסימן", "לדבר", "(מלכים", "א", "יב,", "כא)", "רחבעם", "בן", "שלמה"]

open AdviceReversal
theorem sameEnding : words.drop 23 = passage.drop 23 ∧
    mnemonic (words.drop 29) = some («rehoboam»,«king-solomon») := by decide
def parse (word : Option String) : Option Action :=
  if word = some "בנה" then some .build else if word = some "סתור" then some .demolish else none
theorem reversed : parse words[9]? = advice «rabbi-shimon-b-elazar» false ∧ parse words[11]? = advice «rabbi-shimon-b-elazar» true ∧
    parse words[9]? = parse passage[12]? ∧ parse words[11]? = parse passage[10]? := by decide
theorem outcome : (parse words[11]?).map consequence = some .build ∧
    (parse words[9]?).map consequence = some .demolish ∧ advice «rabbi-shimon-b-elazar» true = parse words[11]? := by
  rw [reversed.1,reversed.2.1]; decide

end Talmud.AdviceOrder
