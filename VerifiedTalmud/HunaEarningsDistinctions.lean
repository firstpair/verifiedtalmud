import VerifiedTalmud.Catalog
/-! 46b:7–9. Read the proposed sources immediately before the two identical rejections in the discussion of Rav Huna’s report. Both identical objections come after the reference to annulling vows and before the distinct reply concerning humiliation and depreciation. -/
namespace Talmud.HunaEarningsDistinctions
open Catalog

def paragraph7 : List String := ["ואלא", "הא", "דא\"ר", "הונא", "אמר", "רב", "מנין", "שמעשה", "הבת", "לאביה", "שנאמר", "(שמות", "כא,", "ז)", "וכי", "ימכור", "איש", "את", "בתו", "לאמה", "מה", "אמה", "מעשה", "ידיה", "לרבה", "אף", "בת", "מעשה", "ידיה", "לאביה", "למה", "לי", "תיפוק", "ליה", "מבנעוריה", "בית", "אביה", "אלא", "ההוא", "בהפרת", "נדרים", "הוא", "דכתיב"]
def paragraph8 : List String := ["וכ\"ת", "נילף", "מינה", "ממונא", "מאיסורא", "לא", "ילפינן", "וכ\"ת", "נילף", "מקנסא", "ממונא", "מקנסא", "לא", "ילפינן"]
def paragraph9 : List String := ["וכ\"ת", "נילף", "מבושת", "ופגם", "שאני", "בושת", "ופגם", "דאביה", "נמי", "שייך", "ביה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 48).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 1 = ["הונא"]) else
  if p = «rav» then decide ((words.drop 5).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 46).take 4 = ["ממונא", "מאיסורא", "לא", "ילפינן"] ∧
     (words.drop 53).take 4 = ["ממונא", "מקנסא", "לא", "ילפינן"]) ∧
    (hits.map (fun n => letters (words.getD (n-1) "")) = ["מאיסורא","מקנסא"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 39).take 4 = ["בהפרת", "נדרים", "הוא", "דכתיב"] ∧
     (words.drop 61).take 3 = ["שאני", "בושת", "ופגם"]) ∧
    (39 < hits.headD 0 ∧ hits.reverse.headD 0 < 61) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HunaEarningsDistinctions
