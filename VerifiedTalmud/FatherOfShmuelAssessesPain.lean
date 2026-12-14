import VerifiedTalmud.Catalog
/-! 85a:4–6. Count damage, pain, medical costs, loss of livelihood and humiliation once each; so the first formulation does not isolate pain. The flags mark a hand already condemned by the government, so its loss is no damage, and comparing removal by sword with removal by a painful drug. What a person would pay for the painless way measures the pain. -/
namespace Talmud.FatherOfShmuelAssessesPain
open Catalog

def paragraph4 : List String := ["אמר", "אבוה", "דשמואל", "אומדין", "כמה", "אדם", "רוצה", "ליטול", "לקטוע", "לו", "ידו", "לקטוע", "לו", "ידו", "לא", "צער", "לחודיה", "הוא", "הא", "כולהו", "חמשה", "דברים", "איכא", "ועוד", "בשופטני", "עסקינן", "אלא", "לקטוע", "ידו", "הקטועה", "ידו", "הקטועה", "נמי", "לא", "צער", "לחודיה", "איכא", "הא", "צער", "ובושת", "איכא", "דכסיפא", "ליה", "מילתא", "למשקל", "מבשרו", "למשדייה", "לכלבים"]
def paragraph5 : List String := ["אלא", "אומדין", "כמה", "אדם", "רוצה", "ליטול", "לקטוע", "לו", "ידו", "המוכתב", "למלכות", "בין", "סם", "לסייף", "אמרי", "הכא", "נמי", "לא", "שקיל", "ומצער", "נפשיה"]
def paragraph6 : List String := ["אלא", "אומדין", "כמה", "אדם", "רוצה", "ליתן", "לקטוע", "לו", "ידו", "המוכתב", "למלכות", "בין", "סייף", "לסם"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev damages (n p h l s : Nat) : Nat := n + p + h + l + s
abbrev assessesOnlyPain (handCondemned comparesSwordAndPoison : Bool) := handCondemned && comparesSwordAndPoison

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 0).take 3 = ["אמר", "אבוה", "דשמואל"]) else
  false

theorem textualCase (n p h l s : Nat) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 18).take 5 = ["הא", "כולהו", "חמשה", "דברים", "איכא"]) ∧
    (n = 1 → p = 1 → h = 1 → l = 1 → s = 1 → damages n p h l s = 5) := by
  refine ⟨by decide, ?_⟩
  unfold damages
  omega

theorem consequence (c s : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 69).take 14 = ["אלא", "אומדין", "כמה", "אדם", "רוצה", "ליתן", "לקטוע", "לו", "ידו", "המוכתב", "למלכות", "בין", "סייף", "לסם"]) ∧
    (assessesOnlyPain c s = true ↔ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.FatherOfShmuelAssessesPain
