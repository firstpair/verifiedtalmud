import VerifiedTalmud.Catalog
/-! 32a:11–12. The first flag takes Rabbi Shimon’s view, the second asks about burning (otherwise stoning). For the Rabbis stoning is the more severe. Same flags. Rabbi Shimon (ר״ש in the mishna, taken as shimon-bar-yochai) holds burning more severe; the Rabbis answer that stoning is. -/
namespace Talmud.BurningOrStoningWhichIsSevere
open Catalog

def paragraph11 : List String := ["א\"ל", "אי", "הכי", "אימא", "סיפא", "וחכמים", "אומרים", "ידונו", "בשריפה", "שהסקילה", "חמורה", "מאי", "איריא", "דסקילה", "חמורה", "תיפוק", "לי", "דרובא", "נשרפים", "נינהו"]
def paragraph12 : List String := ["א\"ל", "התם", "רבנן", "הוא", "דקאמרו", "ליה", "לר\"ש", "דקאמרת", "שריפה", "חמורה", "לא", "סקילה", "חמורה"]

def words : List String := paragraph11 ++ paragraph12
abbrev moreSevere (shimonView isBurning : Bool) : Bool := if shimonView then isBurning else !isBurning

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 26).take 1 = ["לר\"ש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 6 = ["וחכמים", "אומרים", "ידונו", "בשריפה", "שהסקילה", "חמורה"]) ∧
    (moreSevere false b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 6 = ["דקאמרת", "שריפה", "חמורה", "לא", "סקילה", "חמורה"]) ∧
    (moreSevere true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BurningOrStoningWhichIsSevere
