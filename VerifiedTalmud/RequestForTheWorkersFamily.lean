import VerifiedTalmud.Catalog
/-! 92a:19, 92a:20, 92a:21. An ordinary request to redirect produce to a family member would distinguish transferable earnings from a personal grant if there were no separate restriction. Allow the proposed description of the nazirite as a worker. The independent instruction to avoid the vineyard blocks transfer on either view even if the rule uses a worker verse. Compare a simple family request with the following side’s express provision for a son. Permission under the agreement can arise on either theory of the default grant. Tithes are a separate test. -/
namespace Talmud.RequestForTheWorkersFamily
open Catalog

def paragraph19 : List String := ["תא", "שמע", "מנין", "לפועל", "שאמר", "תנו", "לאשתי", "ובני", "שאין", "שומעין", "לו", "שנאמר", "(דברים", "כג,", "כה)", "ואל", "כליך", "לא", "תתן", "וכי", "תימא", "הכי", "נמי", "נזיר", "אי", "הכי", "משום", "אל", "כליך", "לא", "תתן", "משום", "לך", "לך", "אמרין", "נזירא", "הוא"]
def paragraph20 : List String := ["אין", "הכי", "נמי", "ואיידי", "דקתני", "לה", "בלשון", "פועל", "קא", "נסיב", "לה", "קרא", "דפועל"]
def paragraph21 : List String := ["תא", "שמע", "השוכר", "את", "הפועל", "לקצות", "בתאנים"]
def context92ap12 : List String := ["למאי", "נפקא", "מינה", "דאמר", "תנו", "לאשתי", "ובני", "אי", "אמרת", "משלו", "הוא", "אוכל", "יהבינן", "להו", "אלא", "אי", "אמרת", "משל", "שמים", "הוא", "אוכל", "לדידיה", "זכי", "ליה", "רחמנא", "לאשתו", "ובניו", "לא", "זכי", "להו", "רחמנא", "מאי"]
def context92ap17 : List String := ["תא", "שמע", "נזיר", "שאמר", "תנו", "(לאשתו", "ובניו)", "אין", "שומעין", "לו", "ואי", "אמרת", "משלו", "הוא", "אוכל", "אמאי", "אין", "שומעין", "לו", "התם", "משום", "לך", "לך", "אמרין", "נזירא", "סחור", "סחור", "לכרמא", "לא", "תקרב"]
def context92ap18 : List String := ["תא", "שמע", "פועל", "שאמר", "תנו", "לאשתי", "ובני", "אין", "שומעין", "לו", "ואי", "אמרת", "משלו", "הוא", "אוכל", "אמאי", "אין", "שומעין", "לו", "מאי", "פועל", "נזיר", "והתניא", "נזיר", "והתניא", "פועל", "מידי", "גבי", "הדדי", "תניין"]
def context92bp1 : List String := ["הרי", "זה", "אוכל", "ופטור", "מן", "המעשר", "על", "מנת", "שאוכל", "אני", "ובני", "או", "שיאכל", "בני", "בשכרי", "הוא", "אוכל", "ופטור", "ובנו", "אוכל", "וחייב"]
def words : List String := paragraph19 ++ paragraph20 ++ paragraph21

def transfer (owned keepAway : Bool) := owned && !keepAway
def child (owned keepAway stipulated : Bool) := transfer owned keepAway || stipulated

theorem ordinary (away : Bool) :
    ((context92ap12.drop 21).take 10 = ["לדידיה", "זכי", "ליה", "רחמנא", "לאשתו", "ובניו", "לא", "זכי", "להו", "רחמנא"] ∧
     (words.drop 2).take 9 = ["מנין", "לפועל", "שאמר", "תנו", "לאשתי", "ובני", "שאין", "שומעין", "לו"] ∧
     (words.drop 15).take 4 = ["ואל", "כליך", "לא", "תתן"]) ∧
    (transfer true away ≠ transfer false away ↔ away = false) := by
  refine ⟨by decide, ?_⟩
  cases away <;> decide

theorem special (property : Bool) :
    ((context92ap17.drop 25).take 5 = ["סחור", "סחור", "לכרמא", "לא", "תקרב"] ∧
     (context92ap18.drop 19).take 3 = ["מאי", "פועל", "נזיר"] ∧
     (words.drop 40).take 10 = ["ואיידי", "דקתני", "לה", "בלשון", "פועל", "קא", "נסיב", "לה", "קרא", "דפועל"]) ∧
    (transfer property true = false ∧ transfer property false = property) := by
  refine ⟨by decide, ?_⟩
  cases property <;> decide

theorem stipulation (owned : Bool) :
    ((context92bp1.drop 6).take 5 = ["על", "מנת", "שאוכל", "אני", "ובני"] ∧
     (words.drop 52).take 5 = ["השוכר", "את", "הפועל", "לקצות", "בתאנים"]) ∧
    (child owned false true = true ∧ (child owned false false = true ↔ owned = true)) := by
  refine ⟨by decide, ?_⟩
  cases owned <;> decide

end Talmud.RequestForTheWorkersFamily
