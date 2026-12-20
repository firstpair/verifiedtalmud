import VerifiedTalmud.Catalog
/-! 66a:8, 66a:9. The school of Rabbi Yishmael and the study hall each use their own local names. Mark the solam and ḥargol as the two terms. Changing locality swaps the labels, leaving the pair distinct within each usage. Let each flag describe the requisite sign at the indicated stage, taking other conditions as fixed. The second list of examples finishes on the next side. Presence at one of the stages suffices in either direction of change. -/
namespace Talmud.LocalNamesAndChangingScales
open Catalog

def paragraph8 : List String := ["מאי", "שנא", "התם", "דאמרת", "סלעם", "זה", "רשון", "חרגול", "זה", "ניפול", "ומאי", "שנא", "הכא", "דאמרת", "סלעם", "זה", "ניפול", "חרגול", "זה", "רשון", "מר", "כי", "אתריה", "ומר", "כי", "אתריה:"]
def paragraph9 : List String := ["ובדגים", "כל", "שיש", "לו", "סנפיר", "וקשקשת:", "תנו", "רבנן", "אין", "לו", "עכשיו", "ועתיד", "לגדל", "לאחר", "זמן", "כגון", "הסולתנית", "והעפיאן", "ה\"ז", "מותר", "יש", "לו", "עכשיו", "ועתיד", "להשירן", "בשעה", "שעולה", "מן", "המים", "כגון"]
def context66ap1 : List String := ["במאי", "קמיפלגי", "תנא", "דבי", "רב", "ותנא", "דבי", "רבי", "ישמעאל", "בראשו", "ארוך", "קמיפלגי"]
def context65bp2 : List String := ["אין", "לי", "אלא", "הבא", "ואין", "לו", "גבחת", "הבא", "ויש", "לו", "גבחת", "מנין", "ת\"ל", "(ויקרא", "יא,", "כב)", "סלעם", "זה", "ניפול", "למינהו", "להביא", "את", "האושכף"]
def context65bp3 : List String := ["ואין", "לי", "אלא", "הבא", "ואין", "לו", "גבחת", "הבא", "ויש", "לו", "גבחת", "הבא", "ואין", "לו", "זנב", "הבא", "ויש", "לו", "זנב", "מנין", "ת\"ל", "חרגול", "זה", "רשון", "למינהו", "להביא", "את", "הכרספת", "ואת", "השחלנית"]
def context66bp1 : List String := ["אקונס", "ואפונס", "כספתיאס", "ואכספטיאס", "ואטונס", "ה\"ז", "מותר"]
def words : List String := paragraph8 ++ paragraph9

inductive Name where
  | rashon | nippol
  deriving DecidableEq
def called (secondRegion solam : Bool) : Name := if secondRegion == solam then .nippol else .rashon
def signs (now later : Bool) := now || later

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context66ap1.drop 7).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem exchange (district term : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context65bp2.drop 16).take 3 = ["סלעם", "זה", "ניפול"] ∧
     (context65bp3.drop 21).take 3 = ["חרגול", "זה", "רשון"] ∧
     (words.drop 20).take 6 = ["מר", "כי", "אתריה", "ומר", "כי", "אתריה:"]) ∧
    (called district term = called (!district) (!term) ∧ called district term ≠ called district (!term)) := by
  refine ⟨by decide, ?_⟩
  cases district <;> cases term <;> decide

theorem change (now later : Bool) :
    ((context66bp1.drop 0).take 7 = ["אקונס", "ואפונס", "כספתיאס", "ואכספטיאס", "ואטונס", "ה\"ז", "מותר"] ∧
     (words.drop 34).take 7 = ["אין", "לו", "עכשיו", "ועתיד", "לגדל", "לאחר", "זמן"] ∧
     (words.drop 46).take 5 = ["יש", "לו", "עכשיו", "ועתיד", "להשירן"]) ∧
    (signs now later = signs later now ∧ (signs now later = false ↔ now = false ∧ later = false)) := by
  refine ⟨by decide, ?_⟩
  cases now <;> cases later <;> decide

end Talmud.LocalNamesAndChangingScales
