import VerifiedTalmud.Catalog
/-! 7b:14. Rav Huna’s first response to Rav Ḥisda reads the ambiguous pair as situations in which exactly one lives. On this reading the evidence covers neither matched case. The fuller formulation concerning the membrane pairs like states, including both dead. The two proposed patterns partition all four combinations. This models the cases mentioned, without inferring impurity from silence. -/
namespace Talmud.TwoWaysToPairLifeAndDeath
open Catalog

def words : List String := ["לא", "בין", "הוא", "חי", "ואמו", "מתה", "בין", "הוא", "מת", "ואמו", "חיה", "והתניא", "בין", "הוא", "חי", "ואמו", "חיה", "בין", "הוא", "מת", "ואמו", "מתה", "אי", "תניא", "תניא:"]

def context7bp12 : List String := ["אמר", "רב", "הונא", "עור", "הבא", "כנגד", "פניו", "של", "חמור", "מותר", "מ\"ט", "פירשא", "בעלמא", "הוא"]
def context7bp13 : List String := ["א\"ל", "רב", "חסדא", "תניא", "דמסייע", "לך", "עור", "הבא", "כנגד", "פניו", "של", "אדם", "בין", "חי", "בין", "מת", "טהור", "מאי", "לאו", "בין", "הוא", "חי", "ואמו", "חיה", "בין", "הוא", "מת", "ואמו", "מתה"]
def mixed (infant mother : Bool) := infant != mother
def paired (infant mother : Bool) := infant == mother
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context7bp12.drop 0).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav-chisda» then decide ((context7bp13.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 1).take 10 = ["בין", "הוא", "חי", "ואמו", "מתה", "בין", "הוא", "מת", "ואמו", "חיה"]) ∧
    (((context7bp13.drop 6).take 11 = ["עור", "הבא", "כנגד", "פניו", "של", "אדם", "בין", "חי", "בין", "מת", "טהור"]) ∧ (mixed a a = false ∧ mixed a (!a) = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 11).take 14 = ["והתניא", "בין", "הוא", "חי", "ואמו", "חיה", "בין", "הוא", "מת", "ואמו", "מתה", "אי", "תניא", "תניא:"]) ∧
    (((context7bp13.drop 6).take 11 = ["עור", "הבא", "כנגד", "פניו", "של", "אדם", "בין", "חי", "בין", "מת", "טהור"]) ∧ (paired a b ≠ mixed a b ∧ (paired a b = true ↔ a = b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoWaysToPairLifeAndDeath
