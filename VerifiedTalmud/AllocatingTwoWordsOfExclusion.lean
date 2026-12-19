import VerifiedTalmud.Catalog
/-! 73b:4. Use zero for no exclusion and positive numbers for the two textual slots. In the first reading the animal and Sabbath examples share one slot. This formalizes the distribution of words. Rabbi Shimon ben Yoḥai assigns separate terms to the animal and Sabbath cases. Renumbering changes which word covers the animal case without removing its exclusion. -/
namespace Talmud.AllocatingTwoWordsOfExclusion
open Catalog

def words : List String := ["ולכתוב", "רחמנא", "חטא", "מות", "ולא", "בעי", "נער", "ונערה", "אין", "ה\"נ", "ואלא", "נער", "נערה", "חד", "למעוטי", "עובד", "עבודת", "כוכבים", "וחד", "למעוטי", "בהמה", "ושבת"]

def context73bp5 : List String := ["ולר\"ש", "בן", "יוחי", "דאמר", "עובד", "עבודת", "כוכבים", "ניתן", "להצילו", "בנפשו", "למה", "לי", "חד", "למעוטי", "בהמה", "וחד", "למעוטי", "שבת"]
inductive Case where
  | idolatry | animal | sabbath
  deriving DecidableEq
def number (shimon : Bool) : Case → Nat
  | .idolatry => if shimon then 0 else 1
  | .animal => if shimon then 1 else 2
  | .sabbath => 2
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context73bp5.drop 0).take 3 = ["ולר\"ש", "בן", "יוחי"]) else
  false

theorem textualCase (a : Case) :
    ((words.drop 2).take 6 = ["חטא", "מות", "ולא", "בעי", "נער", "ונערה"] ∧
     (words.drop 13).take 9 = ["חד", "למעוטי", "עובד", "עבודת", "כוכבים", "וחד", "למעוטי", "בהמה", "ושבת"]) ∧
    (number false a ≠ 0 ∧ (number false a = number false .animal ↔ a ≠ .idolatry)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Case) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 3 = ["ואלא", "נער", "נערה"] ∧
     (words.drop 18).take 4 = ["וחד", "למעוטי", "בהמה", "ושבת"]) ∧
    (((context73bp5.drop 12).take 6 = ["חד", "למעוטי", "בהמה", "וחד", "למעוטי", "שבת"]) ∧ ((number true a = 0 ↔ a = .idolatry) ∧ number true .animal ≠ number true .sabbath)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AllocatingTwoWordsOfExclusion
