import VerifiedTalmud.Catalog
/-! 80b:8–10. The first flag says the view is Rabbi Shimon’s, the second that the method in question is burning. For him burning is more severe, so all are stoned, the lighter death. Rabbi Shimon of the mishna is Rabbi Shimon ben Yoḥai. They hold stoning the more severe, and argue with Rabbi Shimon on his own premise. Shmuel’s praise of Rav Yehuda follows. -/
namespace Talmud.BurningOrStoningTheMoreSevere
open Catalog

def paragraph8 : List String := ["הנסקלין", "בנשרפין", "ר\"ש", "אומר", "ידונו", "בסקילה", "שהשריפה", "חמורה", "אי", "הכי", "אימא", "סיפא", "וחכ\"א", "ידונו", "בשריפה", "שהסקילה", "חמורה", "תיפוק", "ליה", "דרובה", "נשרפין", "נינהו"]
def paragraph9 : List String := ["התם", "רבנן", "הוא", "דקאמרו", "ליה", "לר\"ש", "לדידך", "דאמרת", "שריפה", "חמורה", "לא", "סקילה", "חמורה"]
def paragraph10 : List String := ["אמר", "ליה", "שמואל", "לרב", "יהודה", "שיננא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev moreSevere (shimonView isBurning : Bool) : Bool := shimonView == isBurning

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["הנסקלין", "בנשרפין", "ר\"ש"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 35).take 3 = ["אמר", "ליה", "שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 38).take 3 = ["לרב", "יהודה", "שיננא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 4).take 4 = ["ידונו", "בסקילה", "שהשריפה", "חמורה"]) ∧
    (moreSevere true true = true ∧ moreSevere true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 28).take 7 = ["לדידך", "דאמרת", "שריפה", "חמורה", "לא", "סקילה", "חמורה"]) ∧
    (moreSevere false false = true ∧ moreSevere false b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BurningOrStoningTheMoreSevere
