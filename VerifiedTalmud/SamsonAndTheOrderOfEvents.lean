import VerifiedTalmud.Catalog
/-! 4b:18–20. Samson’s reported act need not involve touching those struck. Even supposing death has occurred, the case without touch is a counterexample to the proposed inference. The verse blocks an earlier stripping. Even assuming touch during the taking, the men may still have been dying. The answer appeals to tradition instead of inferring death at that moment. -/
namespace Talmud.SamsonAndTheOrderOfEvents
open Catalog

def paragraph18 : List String := ["ומנלן", "דאיטמי", "למתים", "אילימא", "מדכתיב", "(שופטים", "טו,", "טז)", "בלחי", "החמור", "הכיתי", "אלף", "איש", "דילמא", "גרויי", "גרי", "בהו", "ולא", "נגע", "בהו"]
def paragraph19 : List String := ["אלא", "מהכא", "(שופטים", "יד,", "יט)", "ויך", "מהם", "שלשים", "איש", "ויקח", "את", "חליצותם", "דילמא", "אשלחינון", "ברישא", "והדר", "קטלינן", "ויך", "ויקח", "כתיב"]
def paragraph20 : List String := ["ודילמא", "גוססין", "שוינן", "אלא", "גמרא", "גמירי", "לה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
def context4bp17 : List String := ["ושמשון", "לאו", "נזיר", "הוה", "והכתיב", "(שופטים", "יג,", "ה)", "כי", "נזיר", "אלהים", "יהיה", "הנער", "מן", "הבטן", "התם", "מלאך", "הוא", "דקאמר"]
def contactAfterDeath (touched struckFirst deadByThen : Bool) :=
  touched && struckFirst && deadByThen
def inPassage (p : Person) : Bool :=
  if p = «samson» then decide ((context4bp17.drop 0).take 1 = ["ושמשון"]) else
  false

theorem textualCase (first : Bool) :
    (inPassage «samson» = true ∧
     (words.drop 0).take 3 = ["ומנלן", "דאיטמי", "למתים"] ∧
     (words.drop 8).take 5 = ["בלחי", "החמור", "הכיתי", "אלף", "איש"] ∧
     (words.drop 17).take 3 = ["ולא", "נגע", "בהו"]) ∧
    (contactAfterDeath false first true = false ∧ contactAfterDeath true true true = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> decide

theorem consequence (died : Bool) :
    (inPassage «samson» = true ∧
     (words.drop 25).take 7 = ["ויך", "מהם", "שלשים", "איש", "ויקח", "את", "חליצותם"] ∧
     (words.drop 37).take 3 = ["ויך", "ויקח", "כתיב"] ∧
     (words.drop 40).take 3 = ["ודילמא", "גוססין", "שוינן"] ∧
     (words.drop 43).take 4 = ["אלא", "גמרא", "גמירי", "לה"]) ∧
    (contactAfterDeath true true died = true ↔ died = true) := by
  refine ⟨by decide, ?_⟩
  cases died <;> decide

end Talmud.SamsonAndTheOrderOfEvents
