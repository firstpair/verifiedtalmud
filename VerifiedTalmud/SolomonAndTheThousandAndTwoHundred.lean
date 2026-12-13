import VerifiedTalmud.Catalog
/-! 35b:16–17. The two hundred are one sixth of the combined sum but one fifth of the thousand alone. Both identities hold at every positive scale, while taking the larger component as the sixth’s denominator fails. Keeping the larger component fixed, the equation for a one-sixth share of the whole uniquely determines the smaller component. This concerns the ratio in Shmuel’s reading. -/
namespace Talmud.SolomonAndTheThousandAndTwoHundred
open Catalog

def paragraph16 : List String := ["כל", "שלמה", "האמורין", "בשה\"ש", "קדש", "שיר", "למי", "שהשלום", "שלו", "חוץ", "מזה", "(שיר", "השירים", "ח,", "יב)", "כרמי", "שלי", "לפני", "האלף", "לך", "שלמה", "שלמה", "לדידיה", "ומאתים", "לנוטרים", "את", "פריו", "רבנן", "וי\"א", "אף", "זה", "חול", "(שיר", "השירים", "ג,", "ז)", "הנה", "מטתו", "שלשלמה", "ששים"]
def paragraph17 : List String := ["אף", "זה", "ולא", "מיבעי", "האיך", "אלא", "הא", "דאמר", "שמואל", "מלכותא", "דקטלא", "חד", "משיתא", "בעלמא", "לא", "מיענשא", "שנאמר", "כרמי", "שלי", "לפני", "האלף", "לך", "שלמה", "למלכותא", "דרקיעא", "ומאתים", "לנוטרים", "את", "פריו", "למלכותא", "דארעא", "שמואל", "לא", "כת\"ק", "ולא", "כי\"א"]

def words : List String := paragraph16 ++ paragraph17
def share (k : Nat) := 200*k
def royal (k : Nat) := 1000*k

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 1).take 1 = ["שלמה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 48).take 1 = ["שמואל"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «king-solomon» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 3 = ["האלף", "לך", "שלמה"] ∧
     (words.drop 23).take 4 = ["ומאתים", "לנוטרים", "את", "פריו"] ∧
     (words.drop 51).take 2 = ["חד", "משיתא"]) ∧
    (0 < k → 6*share k = royal k+share k ∧ 5*share k = royal k ∧ 6*share k ≠ royal k) := by
  refine ⟨by decide, ?_⟩
  unfold share royal
  omega

theorem consequence (k x : Nat) :
    (inPassage «king-solomon» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 60).take 5 = ["האלף", "לך", "שלמה", "למלכותא", "דרקיעא"] ∧
     (words.drop 65).take 6 = ["ומאתים", "לנוטרים", "את", "פריו", "למלכותא", "דארעא"]) ∧
    (6*x = royal k+x ↔ x = share k) := by
  refine ⟨by decide, ?_⟩
  unfold share royal
  omega

end Talmud.SolomonAndTheThousandAndTwoHundred
