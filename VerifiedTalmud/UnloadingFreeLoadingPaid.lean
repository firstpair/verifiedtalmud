import VerifiedTalmud.Catalog
/-! 32a:18–19. The first flag says the help is unloading, the second follows Rabbi Shimon. For the Rabbis unloading is free and loading paid. Rabbi Shimon (ר״ש in a baraita) is taken to be Rabbi Shimon bar Yoḥai. If loading were free, unloading, which involves animal suffering and loss, would follow a fortiori and need no verse; so the verse teaches that loading is paid. On Rabbi Shimon’s view both are free. -/
namespace Talmud.UnloadingFreeLoadingPaid
open Catalog

def paragraph18 : List String := ["אלא", "מצוה", "מן", "התורה", "לפרוק", "בחנם", "ולא", "לטעון", "בחנם", "אלא", "בשכר", "ר\"ש", "אומר", "אף", "לטעון", "בחנם", "תנינא", "להא", "דת\"ר", "פריקה", "בחנם", "טעינה", "בשכר", "ר\"ש", "אומר", "זו", "וזו", "בחנם"]
def paragraph19 : List String := ["מאי", "טעמייהו", "דרבנן", "דאי", "ס\"ד", "כר\"ש", "לכתוב", "רחמנא", "טעינה", "ולא", "בעי", "פריקה", "ואנא", "אמינא", "ומה", "טעינה", "דלית", "בה", "צער", "בעלי", "חיים", "וליכא", "חסרון", "כיס", "חייב", "פריקה", "דאית", "בה", "צער", "בעלי", "חיים", "וחסרון", "כיס", "לא", "כל", "שכן", "אלא", "למאי", "הלכתא", "כתביה", "רחמנא", "לומר", "לך", "פריקה", "בחנם", "טעינה", "בשכר"]

def words : List String := paragraph18 ++ paragraph19
abbrev freeOfCharge (unloading simeon : Bool) : Bool := unloading || simeon

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 4 = ["פריקה", "בחנם", "טעינה", "בשכר"]) ∧
    (freeOfCharge true false = true ∧ freeOfCharge false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 42).take 7 = ["ומה", "טעינה", "דלית", "בה", "צער", "בעלי", "חיים"]) ∧
    (freeOfCharge a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.UnloadingFreeLoadingPaid
