import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 9b:2–3. The flags mark asking a guest about food and drink and asking him about his wife. A guest is asked only the former; asking about his wife was improper. Rabbi Yonatan here is the Amora, teacher of Rabbi Shmuel bar Naḥmani. The flags mark that he is a descendant of Noah and that he should have learned the law. Failing to learn is no excuse. -/
namespace Talmud.ReturnTheMansWifeInAnyCase
open Catalog

def paragraph2 : List String := ["אלא", "כדאמר", "ר'", "שמואל", "בר", "נחמני", "דאמר", "ר'", "שמואל", "בר", "נחמני", "אמר", "ר'", "יונתן", "הכי", "קאמר", "ליה", "(בראשית", "כ,", "ז)", "ועתה", "השב", "(את)", "אשת", "האיש", "מכל", "מקום", "ודקאמרת", "הגוי", "גם", "צדיק", "תהרוג", "הלא", "הוא", "אמר", "לי", "אחותי", "היא", "וגו'", "נביא", "הוא", "וממך", "למד", "אכסנאי", "הוא", "שבא", "לעיר", "על", "עסקי", "אכילה", "ושתייה", "שואלין", "אותו", "כלום", "שואלין", "אותו", "אשתך", "זו", "אחותך", "זו"]
def paragraph3 : List String := ["מכאן", "שבן", "נח", "נהרג", "שהיה", "לו", "ללמוד", "ולא", "למד:"]

def words : List String := paragraph2 ++ paragraph3
abbrev guestAsked (aboutFood aboutWife : Bool) : Bool := aboutFood && !aboutWife
abbrev executed (noahide shouldHaveLearned : Bool) : Bool := noahide && shouldHaveLearned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 6).take 6 = ["דאמר", "ר'", "שמואל", "בר", "נחמני", "אמר"]) else
  if p = «rabbi-yonatan-reported-by-shmuel-bar-nahmani» then decide ((words.drop 11).take 4 = ["אמר", "ר'", "יונתן", "הכי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «abimelech-of-gerar» then decide ((paragraph2.drop 14).take 3 = ["הכי", "קאמר", "ליה"]) else
  if p = «abraham» then decide ((paragraph2.drop 33).take 3 = ["הוא", "אמר", "לי"]) else
  if p = «sarah» then decide ((paragraph2.drop 36).take 2 = ["אחותי", "היא"]) else
  false

theorem textualCase (f w : Bool) :
    (participant «abimelech-of-gerar» = true ∧
     participant «abraham» = true ∧
     participant «sarah» = true) ∧
    ((inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true ∧
     (words.drop 47).take 6 = ["על", "עסקי", "אכילה", "ושתייה", "שואלין", "אותו"]) ∧
    (guestAsked f w = true ↔ f = true ∧ w = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

theorem consequence (n s : Bool) :
    (participant «abimelech-of-gerar» = true ∧
     participant «abraham» = true ∧
     participant «sarah» = true) ∧
    ((inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true ∧
     (words.drop 60).take 5 = ["מכאן", "שבן", "נח", "נהרג", "שהיה"]) ∧
    (executed n s = true ↔ n = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

end Talmud.ReturnTheMansWifeInAnyCase
