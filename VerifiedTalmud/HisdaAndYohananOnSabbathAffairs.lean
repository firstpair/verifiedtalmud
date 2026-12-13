import VerifiedTalmud.Catalog
/-! 150a:11. The same prepositional phrase occurs four times. Its last occurrence closes the paragraph and follows the reference to communal affairs. One precedes Elazar, the second comes between his name and Yohanan’s, and the last two follow Yohanan. Thus the number of occurrences is not the number of separate attributions. -/
namespace Talmud.HisdaAndYohananOnSabbathAffairs
open Catalog

def words : List String := ["ודיבור", "מי", "אסיר", "והא", "רב", "חסדא", "ורב", "המנונא", "דאמרי", "תרוייהו", "חשבונות", "של", "מצוה", "מותר", "לחשבן", "בשבת", "וא\"ר", "אלעזר", "פוסקים", "צדקה", "לעניים", "בשבת", "וא\"ר", "יעקב", "בר", "אידי", "אמר", "רבי", "יוחנן", "מפקחין", "פיקוח", "נפש", "ופיקוח", "רבים", "בשבת", "והולכין", "לבתי", "כנסיות", "לפקח", "על", "עסקי", "רבים", "בשבת"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 15).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 17).take 1 = ["אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 3 = ["חשבונות", "של", "מצוה"] ∧
     (words.drop 18).take 3 = ["פוסקים", "צדקה", "לעניים"] ∧
     (words.drop 30).take 4 = ["פיקוח", "נפש", "ופיקוח", "רבים"] ∧
     (words.drop 38).take 4 = ["לפקח", "על", "עסקי", "רבים"]) ∧
    (hits.length = 4 ∧ hits.getLast?.getD 0 + 1 = words.length ∧ 40 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 2 = ["וא\"ר", "אלעזר"] ∧
     (words.drop 26).take 3 = ["אמר", "רבי", "יוחנן"] ∧
     (words.drop 35).take 3 = ["והולכין", "לבתי", "כנסיות"]) ∧
    ((hits.filter (· < 16)).length = 1 ∧ (hits.filter (· < 26)).length = 2 ∧ (hits.filter (· > 26)).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisdaAndYohananOnSabbathAffairs
