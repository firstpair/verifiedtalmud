import VerifiedTalmud.Catalog
/-! 13b:18–19. The preceding exchange identifies Haman speaking to Ahasuerus. The claims about dispersion and usefulness belong to the accusation in this speech. Haman alleges continued drinking after removal of a fly and refusal after royal contact. The theorem records his rhetoric. -/
namespace Talmud.TheStructureOfHamansAccusations
open Catalog

def paragraph18 : List String := ["שמא", "תאמר", "קרחה", "אני", "עושה", "במלכותך", "מפוזרין", "הם", "בין", "העמים", "שמא", "תאמר", "אית", "הנאה", "מינייהו", "מפורד", "כפרידה", "זו", "שאינה", "עושה", "פירות", "ושמא", "תאמר", "איכא", "מדינתא", "מינייהו", "ת\"ל", "בכל", "מדינות", "מלכותך"]
def paragraph19 : List String := ["ודתיהם", "שונות", "מכל", "עם", "דלא", "אכלי", "מינן", "ולא", "נסבי", "מינן", "ולא", "מנסבי", "לן", "ואת", "דתי", "המלך", "אינם", "עושים", "דמפקי", "לכולא", "שתא", "בשה\"י", "פה\"י", "ולמלך", "אין", "שוה", "להניחם", "דאכלו", "ושתו", "ומבזו", "ליה", "למלכות", "ואפילו", "נופל", "זבוב", "בכוסו", "של", "אחד", "מהן", "זורקו", "ושותהו", "ואם", "אדוני", "המלך", "נוגע", "בכוסו", "של", "אחד", "מהן", "חובטו", "בקרקע", "ואינו", "שותהו"]

def words : List String := paragraph18 ++ paragraph19
abbrev concerns436 := ["vacancy","benefit","province"]
abbrev alleged436 (royal : Bool) := if royal then ("discard cup",false) else ("remove fly",true)

def inPassage (p : Person) : Bool :=
  if p = «haman» then decide ((words.drop 3).take 2 = ["אני", "עושה"]) else
  if p = «ahasuerus» then decide ((words.drop 72).take 2 = ["אדוני", "המלך"]) else
  false

theorem textualCase  :
    (inPassage «haman» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 0).take 6 = ["שמא", "תאמר", "קרחה", "אני", "עושה", "במלכותך"] ∧
     (words.drop 10).take 5 = ["שמא", "תאמר", "אית", "הנאה", "מינייהו"] ∧
     (words.drop 21).take 5 = ["ושמא", "תאמר", "איכא", "מדינתא", "מינייהו"]) ∧
    (concerns436.length = 3 ∧ concerns436[2]? = some "province") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «haman» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 62).take 9 = ["ואפילו", "נופל", "זבוב", "בכוסו", "של", "אחד", "מהן", "זורקו", "ושותהו"] ∧
     (words.drop 71).take 12 = ["ואם", "אדוני", "המלך", "נוגע", "בכוסו", "של", "אחד", "מהן", "חובטו", "בקרקע", "ואינו", "שותהו"]) ∧
    ((alleged436 r).2 = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheStructureOfHamansAccusations
