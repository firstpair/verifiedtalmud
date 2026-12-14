import VerifiedTalmud.Catalog
/-! 62b:2–4. The flags record what lies in his power now. The reply grants the first and questions the second. One coin is given for betrothal today and one for betrothal after a divorce. -/
namespace Talmud.BetrothalAfterDivorce
open Catalog

def paragraph2 : List String := ["מתקיף", "לה", "ר'", "אבא", "בר", "ממל", "אלא", "מעתה", "הנותן", "פרוטה", "לשפחתו", "ואמר", "הרי", "את", "מקודשת", "לי", "לאחר", "שאשתחרריך", "ה\"נ", "דהוו", "קידושין", "הכי", "השתא", "התם", "מעיקרא", "בהמה", "השתא", "דעת", "אחרת"]
def paragraph3 : List String := ["ואלא", "הא", "דאמר", "ר'", "אושעיא", "הנותן", "פרוטה", "לאשתו", "ואמר", "לה", "הרי", "את", "מקודשת", "לי", "לאחר", "שאגרשיך", "אינה", "מקודשת", "ה\"נ", "לר'", "יוחנן", "דהוו", "קידושין", "נהי", "דבידו", "לגרשה", "בידו", "לקדשה"]
def paragraph4 : List String := ["תפשוט", "דבעי", "רב", "אושעיא", "הנותן", "שתי", "פרוטות", "לאשה", "באחת", "אמר", "לה", "התקדשי", "לי", "היום", "ובאחת", "אמר", "לה", "התקדשי", "לי", "לאחר", "שאגרשיך", "תפשוט", "מינה", "דלא", "הוו", "קידושין", "דלמא", "כי", "היכי", "דתפסי", "קידושין", "השתא", "תפסי", "נמי", "לאחר", "כן"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev effective (canDivorce canBetroth : Bool) := canDivorce && canBetroth

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 3).take 3 = ["אבא", "בר", "ממל"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 33).take 1 = ["אושעיא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 49).take 1 = ["יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 52).take 5 = ["נהי", "דבידו", "לגרשה", "בידו", "לקדשה"]) ∧
    (effective true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 61).take 4 = ["הנותן", "שתי", "פרוטות", "לאשה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BetrothalAfterDivorce
