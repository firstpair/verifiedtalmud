import VerifiedTalmud.Catalog
/-! 34b:6–8. Model the counting argument using disjoint groups. Other animals enter only on the unaffected side. The model assigns no numerical legal threshold to the expression minority of a minority. Assume a strict majority within the calves and determine how many other unaffected animals are needed to reverse it. -/
namespace Talmud.OnyakiMinorityDilution
open Catalog

def paragraph6 : List String := ["וגבינת", "בית", "אונייקי:", "ארשב\"ל", "מפני", "מה", "אסרו", "גבינת", "אונייקי", "מפני", "שרוב", "עגלים", "של", "אותה", "עיר", "נשחטין", "לעבודת", "כוכבים", "מאי", "איריא", "רוב", "עגלים", "אפילו", "מיעוט", "נמי", "דהא", "ר\"מ", "חייש", "למיעוטא"]
def paragraph7 : List String := ["אי", "אמרת", "רוב", "איכא", "מיעוט"]
def paragraph8 : List String := ["אלא", "אי", "אמרת", "מיעוט", "כיון", "דאיכא", "רוב", "עגלים", "דאין", "נשחטין", "לעבודת", "כוכבים", "ואיכא", "נמי", "שאר", "בהמות", "דאין", "נשחטין", "לעבודת", "כוכבים", "ה\"ל", "מיעוטא", "דמיעוטא", "ומיעוטא", "דמיעוטא", "לא", "חייש", "ר\"מ"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def minority (affected unaffected : Nat) := affected < unaffected

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 1 = ["ארשב\"ל"]) else
  if p = «rabbi-meir» then decide ((words.drop 26).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 40).take 6 = ["רוב", "עגלים", "דאין", "נשחטין", "לעבודת", "כוכבים"] ∧
     (words.drop 46).take 4 = ["ואיכא", "נמי", "שאר", "בהמות"]) ∧
    (minority a b → minority a (b+c)) := by
  refine ⟨by decide, ?_⟩
  unfold minority
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 4 = ["מאי", "איריא", "רוב", "עגלים"] ∧
     (words.drop 54).take 3 = ["ה\"ל", "מיעוטא", "דמיעוטא"]) ∧
    (b < a → (minority a (b+c) ↔ a-b < c)) := by
  refine ⟨by decide, ?_⟩
  unfold minority
  omega

end Talmud.OnyakiMinorityDilution
