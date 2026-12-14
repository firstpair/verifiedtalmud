import VerifiedTalmud.Catalog
/-! 38b:19–20. The first flag marks knowing how to answer as Rav Idit did; the second marks facing a heretic. The first flag marks the angel of the verse, whom Rav Idit identifies as Metatron; the second marks a role as guide. Metatron has no catalog entry and is not linked. -/
namespace Talmud.AnsweringHereticsLikeRavIdit
open Catalog

def paragraph19 : List String := ["אמר", "רב", "נחמן", "האי", "מאן", "דידע", "לאהדורי", "למינים", "כרב", "אידית", "ליהדר", "ואי", "לא", "לא", "ליהדר", "אמר", "ההוא", "מינא", "לרב", "אידית", "כתיב", "(שמות", "כד,", "א)", "ואל", "משה", "אמר", "עלה", "אל", "ה'", "עלה", "אלי", "מיבעי", "ליה", "א\"ל", "זהו", "מטטרון", "ששמו", "כשם", "רבו", "דכתיב", "(שמות", "כג,", "כא)", "כי", "שמי", "בקרבו"]
def paragraph20 : List String := ["אי", "הכי", "ניפלחו", "ליה", "כתיב", "(שמות", "כג,", "כא)", "אל", "תמר", "בו", "אל", "תמירני", "בו", "אם", "כן", "לא", "ישא", "לפשעכם", "למה", "לי", "א\"ל", "הימנותא", "בידן", "דאפילו", "בפרוונקא", "נמי", "לא", "קבילניה", "דכתיב", "(שמות", "לג,", "טו)", "ויאמר", "אליו", "אם", "אין", "פניך", "הולכים", "וגו'"]

def words : List String := paragraph19 ++ paragraph20
abbrev shouldRespond (knowsLikeIdit facingHeretic : Bool) := !facingHeretic || knowsLikeIdit
abbrev accepted (isAngel asGuide : Bool) := !isAngel && asGuide

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 4 = ["אמר", "רב", "נחמן", "האי"]) else
  if p = «rav-idit» then decide ((words.drop 8).take 3 = ["כרב", "אידית", "ליהדר"]) else
  if p = «moses» then decide ((words.drop 24).take 3 = ["ואל", "משה", "אמר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-idit» = true ∧
     inPassage «moses» = true ∧
     (words.drop 3).take 12 = ["האי", "מאן", "דידע", "לאהדורי", "למינים", "כרב", "אידית", "ליהדר", "ואי", "לא", "לא", "ליהדר"]) ∧
    (shouldRespond k true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-idit» = true ∧
     inPassage «moses» = true ∧
     (words.drop 71).take 5 = ["דאפילו", "בפרוונקא", "נמי", "לא", "קבילניה"]) ∧
    (accepted true g = false ∧ accepted false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AnsweringHereticsLikeRavIdit
