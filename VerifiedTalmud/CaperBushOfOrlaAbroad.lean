import VerifiedTalmud.Catalog
/-! 36a:18. He throws away the caper berries and eats the outer husks; the first flag marks that the berries are the fruit, which orla forbids even abroad. The husks are not fruit, so orla does not forbid them wherever they grow; the Gemara then contrasts the blessing over them. -/
namespace Talmud.CaperBushOfOrlaAbroad
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "צלף", "של", "ערלה", "בחוצה", "לארץ", "זורק", "את", "האביונות", "ואוכל", "את", "הקפריסין", "למימרא", "דאביונות", "פירי", "וקפריסין", "לאו", "פירי", "ורמינהו", "על", "מיני", "נצפה", "על", "העלים", "ועל", "התמרות", "אומר", "בורא", "פרי", "האדמה", "ועל", "האביונות", "ועל", "הקפריסין", "אומר", "בורא", "פרי", "העץ"]

abbrev orlaForbidden (isFruit doubtfulAbroad : Bool) := isFruit

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 4).take 2 = ["רב", "צלף"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 6 = ["זורק", "את", "האביונות", "ואוכל", "את", "הקפריסין"]) ∧
    (orlaForbidden true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 6 = ["למימרא", "דאביונות", "פירי", "וקפריסין", "לאו", "פירי"]) ∧
    (orlaForbidden false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CaperBushOfOrlaAbroad
