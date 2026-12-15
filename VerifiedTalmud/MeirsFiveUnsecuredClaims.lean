import VerifiedTalmud.Catalog
/-! 95a:13–16. Group support of the wife’s children together and distinguish produce from improvement. Debt and marriage denote the two documents lacking security. Assume one established claim and no competing creditors. Exclude sold property from the available fund in this proposed proof. -/
namespace Talmud.MeirsFiveUnsecuredClaims
open Catalog

def paragraph13 : List String := ["תא", "שמע", "חמשה", "גובין", "מן", "המחוררין"]
def paragraph14 : List String := ["ואלו", "הן", "פירות", "ושבח", "פירות", "והמקבל", "עליו", "לזון", "בן", "אשתו", "ובת", "אשתו", "וגט", "חוב", "שאין", "בו", "אחריות", "וכתובת", "אשה", "שאין", "בה", "אחריות"]
def paragraph15 : List String := ["מאן", "שמעת", "ליה", "דאמר", "אחריות", "לאו", "טעות", "סופר", "הוא", "רבי", "מאיר", "וקתני", "פירות", "ושבח", "פירות"]
def paragraph16 : List String := ["שבח", "פירות", "היכי", "דמי", "כגון", "שגזל", "שדה", "מחבירו", "ומכרה", "לאחר", "והשביחה", "והרי", "היא", "יוצאה", "מתחת", "ידו", "כשהוא", "גובה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
inductive Claim where | produce | improvement | support | debt | marriage deriving DecidableEq
open Claim
abbrev claims := [produce,improvement,support,debt,marriage]
abbrev recover (owed unsold : Nat) := min owed unsold

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 37).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 4 = ["חמשה", "גובין", "מן", "המחוררין"] ∧
     (words.drop 11).take 7 = ["והמקבל", "עליו", "לזון", "בן", "אשתו", "ובת", "אשתו"] ∧
     (words.drop 37).take 6 = ["רבי", "מאיר", "וקתני", "פירות", "ושבח", "פירות"]) ∧
    (claims.Nodup ∧ claims.length = 5 ∧ improvement ∈ claims) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n u : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 3 = ["גובין", "מן", "המחוררין"] ∧
     (words.drop 9).take 2 = ["ושבח", "פירות"] ∧
     (words.drop 53).take 6 = ["והשביחה", "והרי", "היא", "יוצאה", "מתחת", "ידו"]) ∧
    (recover n u = n ↔ n ≤ u) := by
  refine ⟨by decide, ?_⟩
  unfold recover
  omega

end Talmud.MeirsFiveUnsecuredClaims
