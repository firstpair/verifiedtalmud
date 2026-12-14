import VerifiedTalmud.Catalog
/-! 16b:9. The first flag says the world cannot go on without both males and females; the second that sons are nonetheless the more fortunate lot. Rabbi’s words rest on the first. The baraita he cites grants that both are needed but calls fortunate one whose children are sons. -/
namespace Talmud.ConsolationForADaughter
open Catalog

def words : List String := ["רבי", "שמעון", "ברבי", "איתילידא", "ליה", "ברתא", "הוה", "קא", "חלש", "דעתיה", "אמר", "ליה", "אבוה", "רביה", "באה", "לעולם", "אמר", "ליה", "בר", "קפרא", "תנחומין", "של", "הבל", "ניחמך", "אבוך", "[דתניא]", "אי", "אפשר", "לעולם", "בלא", "זכרים", "ובלא", "נקבות", "אלא", "אשרי", "למי", "שבניו", "זכרים", "אוי", "לו", "למי", "שבניו", "נקבות", "אי", "אפשר", "לעולם", "בלא", "בסם", "ובלא", "בורסי", "אשרי", "מי", "שאומנותו", "בוסמי", "אוי", "למי", "שאומנותו", "בורסי"]

abbrev consolationHolds (worldNeedsBoth sonsBetter : Bool) := worldNeedsBoth && !sonsBetter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 0).take 3 = ["רבי", "שמעון", "ברבי"]) else
  if p = «rabi» then decide ((words.drop 10).take 3 = ["אמר", "ליה", "אבוה"]) else
  if p = «bar-kappara» then decide ((words.drop 16).take 4 = ["אמר", "ליה", "בר", "קפרא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 13).take 3 = ["רביה", "באה", "לעולם"]) ∧
    (consolationHolds true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 34).take 4 = ["אשרי", "למי", "שבניו", "זכרים"]) ∧
    (consolationHolds w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ConsolationForADaughter
