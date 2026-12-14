import VerifiedTalmud.Catalog
/-! 57a:14–15. Seven downward for both the bull and the goat, then one upward for the goat. The first flag marks an upward sprinkling given first and the second a downward goat sprinkling given before the goat’s upward one, as Rav Pappa’s order would. -/
namespace Talmud.MixedBloodSprinklings
open Catalog

def paragraph14 : List String := ["נתערבו", "לו", "דמים", "בדמים", "במתנות", "האחרונות", "סבר", "רב", "פפא", "קמיה", "דרבא", "למימר", "נותן", "שבע", "למטה", "לשם", "פר", "ולשם", "שעיר", "וחוזר", "ונותן", "אחת", "למעלה", "לשם", "שעיר"]
def paragraph15 : List String := ["אמר", "ליה", "רבא", "עד", "השתא", "קרו", "לן", "טפשאי", "והשתא", "טפשאי", "דטפשאי", "דקא", "מגמרינן", "להו", "ולא", "גמירי", "והא", "קא", "יהיב", "מטה", "דשעיר", "מקמי", "מעלה", "דשעיר", "והתורה", "אמרה", "תן", "למעלה", "ואחר", "כך", "למטה"]

def words : List String := paragraph14 ++ paragraph15
abbrev sprinkles (below above : Nat) : Nat := below + above
abbrev orderOk (aboveFirst belowGoatEarly : Bool) := aboveFirst && !belowGoatEarly

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 7).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 27).take 1 = ["רבא"]) else
  false

theorem textualCase (b a : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 13 = ["נותן", "שבע", "למטה", "לשם", "פר", "ולשם", "שעיר", "וחוזר", "ונותן", "אחת", "למעלה", "לשם", "שעיר"]) ∧
    (b = 7 → a = 1 → sprinkles b a = 8) := by
  refine ⟨by decide, ?_⟩
  unfold sprinkles
  omega

theorem consequence (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 49).take 7 = ["והתורה", "אמרה", "תן", "למעלה", "ואחר", "כך", "למטה"]) ∧
    (orderOk a true = false ∧ orderOk a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MixedBloodSprinklings
