import VerifiedTalmud.Catalog
/-! 74a:2–4. Assume the general sacrificial category is already understood broadly. Animal tithe then adds no class while produce tithe would. If the general term could mean Passover alone, separate mention can clarify its scope. Once broad scope is established, animal tithe again appears redundant. This is the question at this stage. -/
namespace Talmud.TheAmbiguousTitheInTheFoodList
open Catalog

def paragraph2 : List String := ["ת\"ש", "נשתיירו", "בו", "ציצין", "המעכבין", "את", "המילה", "הרי", "זה", "אינו", "אוכל", "לא", "בתרומה", "ולא", "בפסח", "ולא", "בקדשים", "ולא", "במעשר", "מאי", "לאו", "מעשר", "דגן", "לא", "מעשר", "בהמה"]
def paragraph3 : List String := ["מעשר", "בהמה", "היינו", "קדשים", "וליטעמיך", "מי", "לא", "תנן", "פסח", "וקתני", "קדשים"]
def paragraph4 : List String := ["בשלמא", "פסח", "וקדשים", "צריכי", "דאי", "תנא", "פסח", "משום", "דערלות", "בפסח", "כתיבא", "אבל", "קדשים", "אימא", "לא", "ואי", "תנא", "קדשים", "ה\"א", "מאי", "קדשים", "פסח", "אלא", "מעשר", "בהמה", "למה", "לי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev adds143 (animal alreadySacred : Bool) := !(animal && alreadySacred)

theorem textualCase  :
    ((words.drop 19).take 7 = ["מאי", "לאו", "מעשר", "דגן", "לא", "מעשר", "בהמה"] ∧
     (words.drop 26).take 4 = ["מעשר", "בהמה", "היינו", "קדשים"]) ∧
    (adds143 true true = false ∧ adds143 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (broad : Bool) :
    ((words.drop 52).take 7 = ["ואי", "תנא", "קדשים", "ה\"א", "מאי", "קדשים", "פסח"] ∧
     (words.drop 59).take 5 = ["אלא", "מעשר", "בהמה", "למה", "לי"]) ∧
    (adds143 true broad = !broad) := by
  refine ⟨by decide, ?_⟩
  cases broad <;> decide

end Talmud.TheAmbiguousTitheInTheFoodList
