import VerifiedTalmud.Catalog
/-! 6a:12–14. It is revealed retroactively that the witnesses lied; the first flag marks the water testing her, the second merit that suspends it. The water does test her, but merit may suspend it; so the witnesses are not exposed. Rabbi teaches that merit suspends the water and she slowly deteriorates. -/
namespace Talmud.DeteriorationMerritSuspendsTheWater
open Catalog

def paragraph12 : List String := ["אלא", "לבתר", "דשתאי", "אי", "אמרת", "בשלמא", "אין", "המים", "בודקין", "אותה", "שפיר", "אלא", "אי", "אמרת", "מים", "בודקין", "אותה", "תיגלי", "מילתא", "למפרע", "דסהדי", "שקרי", "נינהו"]
def paragraph13 : List String := ["אמר", "ליה", "רב", "יוסף", "לעולם", "אימא", "לך", "מים", "בודקין", "אותה", "והא", "אימור", "זכות", "תולה", "לה"]
def paragraph14 : List String := ["במאי", "קמיפלגי", "במתנוונה", "דרבי", "דתנן", "רבי", "אומר", "זכות", "תולה", "במים", "המרים", "ואינה", "יולדת", "ואינה", "משבחת", "אלא", "מתנוונה", "והולכת", "לסוף", "שהיא", "מתה", "באותה", "מיתה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev waterExposesLiars (waterTests meritSuspends : Bool) := waterTests && !meritSuspends

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 25).take 3 = ["רב", "יוסף", "לעולם"]) else
  if p = «rabi» then decide ((words.drop 43).take 3 = ["רבי", "אומר", "זכות"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 17).take 6 = ["תיגלי", "מילתא", "למפרע", "דסהדי", "שקרי", "נינהו"]) ∧
    (waterExposesLiars true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 33).take 5 = ["והא", "אימור", "זכות", "תולה", "לה"]) ∧
    (waterExposesLiars w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DeteriorationMerritSuspendsTheWater
