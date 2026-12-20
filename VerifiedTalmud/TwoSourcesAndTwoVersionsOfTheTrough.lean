import VerifiedTalmud.Catalog
/-! 45a:3–4, 45a:17. Contact takes on the stricter status. Model redundancy with Rabbi Akiva’s proposed direction of inference from nazirite to sin-offering. The Rabbis distinguish joining quantities from the legal status of flavor, so transfer alone cannot make either text redundant. Rav Yehuda reports the statements concerning dough in cracks. Use the two baraitot for the paired consequences of interposition and violation. Disagreement occurs for a full olive bulk reinforcing the trough or a smaller piece doing no reinforcing. -/
namespace Talmud.TwoSourcesAndTwoVersionsOfTheTrough
open Catalog

def paragraph3 : List String := ["יקדש", "להיות", "כמוה", "שאם", "פסולה", "היא", "תיפסל", "ואם", "כשירה", "היא", "תאכל", "כחמור", "שבה"]
def paragraph4 : List String := ["ורבנן", "נמי", "ניהוי", "נזיר", "וחטאת", "שני", "כתובין", "הבאין", "כאחד", "ואין", "מלמדין"]
def paragraph17 : List String := ["ותניא", "כלישנא", "בתרא", "בצק", "שבסידקי", "עריבה", "במקום", "העשוי", "לחזק"]
def context45ap6 : List String := ["ור\"ע", "מאי", "צריכי", "בשלמא", "אי", "כתב", "רחמנא", "בחטאת", "לא", "גמר", "נזיר", "מינה", "דחולין", "מקדשים", "לא", "גמרינן", "אלא", "לכתוב", "רחמנא", "בנזיר", "ותיתי", "חטאת", "ותגמור", "מיניה", "דהא", "כל", "איסורין", "שבתורה", "קא", "גמר", "מנזיר"]
def context45ap7 : List String := ["ורבנן", "אמרי", "לך", "מיצרך", "צריכי", "חטאת", "להיתר", "מצטרף", "לאיסור", "וחולין", "מקדשים", "לא", "גמר", "ומשרת", "ליתן", "טעם", "כעיקר", "ומכאן", "אתה", "דן", "לכל", "התורה", "כולה"]
def context45ap15 : List String := ["איכא", "דמתני", "לה", "אסיפא", "ואם", "לאו", "בטל", "במיעוטו", "אמר", "רב", "יהודה", "אמר", "שמואל", "לא", "שנו", "אלא", "במקום", "העשוי", "לחזק", "אבל", "במקום", "שאין", "עשוי", "לחזק", "חייב", "לבער", "מכלל", "דכזית", "אפילו", "במקום", "העשוי", "לחזק", "חייב", "לבער"]
def context45ap16 : List String := ["תניא", "כלישנא", "קמא", "תניא", "כלישנא", "בתרא", "תניא", "כלישנא", "קמא", "בצק", "שבסידקי", "עריבה", "במקום", "העשוי", "לחזק", "אינו", "חוצץ", "ואינו", "עובר", "ובמקום", "שאין", "עשוי", "לחזק", "חוצץ", "ועובר", "במה", "דברים", "אמורים", "בכזית", "אבל", "בפחות", "מכזית", "אפילו", "במקום", "שאין", "עשוי", "לחזק", "אינו", "חוצץ", "ואינו", "עובר"]
def context45bp1 : List String := ["אינו", "חוצץ", "ואינו", "עובר", "במקום", "שאין", "עשוי", "לחזק", "חוצץ", "ועובר", "במה", "דברים", "אמורים", "בפחות", "מכזית", "אבל", "בכזית", "אפילו", "במקום", "העשוי", "לחזק", "חוצץ", "ועובר"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph17

def needsBoth (sameLesson canDerive : Bool) := !(sameLesson && canDerive)
def first (bulk patch : Bool) := bulk && !patch
def second (bulk patch : Bool) := bulk || !patch

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context45ap6.drop 0).take 3 = ["ור\"ע", "מאי", "צריכי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context45ap15.drop 8).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context45ap15.drop 11).take 2 = ["אמר", "שמואל"]) else
  false

theorem duplicatedLesson (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (context45ap7.drop 5).take 4 = ["חטאת", "להיתר", "מצטרף", "לאיסור"] ∧
     (context45ap7.drop 13).take 4 = ["ומשרת", "ליתן", "טעם", "כעיקר"] ∧
     (words.drop 3).take 10 = ["שאם", "פסולה", "היא", "תיפסל", "ואם", "כשירה", "היא", "תאכל", "כחמור", "שבה"] ∧
     (words.drop 18).take 6 = ["שני", "כתובין", "הבאין", "כאחד", "ואין", "מלמדין"]) ∧
    (needsBoth true d ≠ needsBoth false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem diagonal (b p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context45ap16.drop 29).take 12 = ["אבל", "בפחות", "מכזית", "אפילו", "במקום", "שאין", "עשוי", "לחזק", "אינו", "חוצץ", "ואינו", "עובר"] ∧
     (context45bp1.drop 15).take 8 = ["אבל", "בכזית", "אפילו", "במקום", "העשוי", "לחזק", "חוצץ", "ועובר"] ∧
     (words.drop 24).take 9 = ["ותניא", "כלישנא", "בתרא", "בצק", "שבסידקי", "עריבה", "במקום", "העשוי", "לחזק"]) ∧
    (first b p ≠ second b p ↔ b = p) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

end Talmud.TwoSourcesAndTwoVersionsOfTheTrough
