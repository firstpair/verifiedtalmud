import VerifiedTalmud.Catalog
/-! 31b:6–8. Six are in this chapter and one in the first; the convert’s nest and the ordinance on which Rav Pappa and Rav Naḥman bar Yitzḥak differ make two more. The first flag marks a convert of our time, the second that the rule was annulled. Rabban Yoḥanan annulled it for fear the money would be misused. -/
namespace Talmud.NineOrdinancesOfBenZakkai
open Catalog

def paragraph6 : List String := ["ת\"ר", "אין", "כהנים", "רשאין", "לעלות", "בסנדליהן", "לדוכן", "וזו", "אחד", "מתשע", "תקנות", "שהתקין", "ריב\"ז", "שית", "דהאי", "פירקא", "וחדא", "דפירקא", "קמא"]
def paragraph7 : List String := ["ואידך", "דתני'", "גר", "שנתגייר", "בזמן", "הזה", "צריך", "שיפריש", "רובע", "לקינו", "אמר", "רשב\"א", "כבר", "נמנה", "עליה", "רבן", "יוחנן", "וביטלה", "מפני", "התקלה"]
def paragraph8 : List String := ["ואידך", "פלוגתא", "דרב", "פפא", "ורב", "נחמן", "בר", "יצחק", "רב", "פפא", "אמר", "כרם", "רבעי", "רב", "נחמן", "בר", "יצחק", "אמר", "לשון", "של", "זהורית"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev total (thisChapter firstChapter others : Nat) : Nat := thisChapter + firstChapter + others
abbrev mustSetAside (convertNow annulled : Bool) : Bool := convertNow && !annulled

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 34).take 3 = ["רבן", "יוחנן", "וביטלה"]) else
  if p = «rav-pappa» then decide ((words.drop 47).take 5 = ["רב", "פפא", "אמר", "כרם", "רבעי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 52).take 6 = ["רב", "נחמן", "בר", "יצחק", "אמר", "לשון"]) else
  false

theorem textualCase (x : Nat) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 13).take 6 = ["שית", "דהאי", "פירקא", "וחדא", "דפירקא", "קמא"]) ∧
    (x = 2 → total 6 1 x = 9) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem consequence (c a : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 31).take 6 = ["כבר", "נמנה", "עליה", "רבן", "יוחנן", "וביטלה"]) ∧
    (mustSetAside c true = false ∧ (mustSetAside true a = true ↔ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.NineOrdinancesOfBenZakkai
