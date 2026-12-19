import VerifiedTalmud.Catalog
/-! 14a:1. Rav Naḥman presses Rav Huna on the proposed attribution to Rabbi Yosei. Represent the quantities by whole subunits of an olive-bulk. On the separate-body test neither amount can borrow from the other. The objection uses the two loaves to test an analogy to separate limbs. Compare aggregation with testing each part alone. This does not assume the attribution survives the answer. -/
namespace Talmud.TwoThighsAndHalfMeasures
open Catalog

def words : List String := ["אלא", "אי", "אמרת", "תרי", "גופי", "נינהו", "מי", "מיצטרפי"]

def context13bp18 : List String := ["איתיביה", "רב", "נחמן", "לרב", "הונא", "(וחכמים", "אומרים)", "לעולם", "אין", "בו", "כרת", "עד", "שיפגל", "בשתיהן", "בכזית", "בשתיהן", "אין", "באחת", "מהן", "לא"]
def context13bp19 : List String := ["מני", "אילימא", "רבנן", "אפילו", "באחת", "מהן", "נמי", "אלא", "פשיטא", "רבי", "יוסי", "אי", "אמרת", "בשלמא", "חד", "גופא", "הוא", "מש\"ה", "מצטרף"]
def reaches (together : Bool) (a b limit : Nat) :=
  if together then limit ≤ a + b else limit ≤ max a b
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context13bp18.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rav-huna» then decide ((context13bp18.drop 3).take 2 = ["לרב", "הונא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context13bp19.drop 9).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (a b o : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 6 = ["אלא", "אי", "אמרת", "תרי", "גופי", "נינהו"]) ∧
    (((context13bp18.drop 11).take 4 = ["עד", "שיפגל", "בשתיהן", "בכזית"] ∧ (context13bp19.drop 14).take 5 = ["חד", "גופא", "הוא", "מש\"ה", "מצטרף"]) ∧ (a < o → b < o → ¬ reaches false a b o)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [reaches]; omega

theorem consequence (a b o : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 2 = ["מי", "מיצטרפי"]) ∧
    (((context13bp18.drop 11).take 4 = ["עד", "שיפגל", "בשתיהן", "בכזית"] ∧ (context13bp19.drop 14).take 5 = ["חד", "גופא", "הוא", "מש\"ה", "מצטרף"]) ∧ ((reaches true a b o ∧ ¬ reaches false a b o) ↔ a < o ∧ b < o ∧ o ≤ a+b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [reaches]; omega

end Talmud.TwoThighsAndHalfMeasures
