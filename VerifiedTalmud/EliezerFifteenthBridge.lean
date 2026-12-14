import VerifiedTalmud.Catalog
/-! 131b:11–13. Check the exact shared clause after the date. A third occurrence precedes the comparison in the introductory ruling. Distinguish the earlier objection about nights from the later objection to reversing the direction of the derivation. -/
namespace Talmud.EliezerFifteenthBridge
open Catalog

def paragraph11 : List String := ["מצה", "וכל", "מכשיריה", "דוחין", "את", "השבת", "דברי", "ר\"א", "מנא", "ליה", "לר\"א", "הא", "אי", "מעומר", "ושתי", "הלחם", "שכן", "צורך", "גבוה", "אי", "מלולב", "שכן", "טעון", "ארבעה", "מינים", "אי", "מסוכה", "שכן", "נוהגת", "בלילות", "כבימים"]
def paragraph12 : List String := ["אלא", "גמר", "חמשה", "עשר", "חמשה", "עשר", "מחג", "הסוכות", "מה", "להלן", "מכשיריה", "דוחין", "את", "השבת", "אף", "כאן", "מכשיריה", "דוחין", "את", "השבת"]
def paragraph13 : List String := ["וליכתוב", "רחמנא", "במצה", "וניתו", "הנך", "וליגמור", "מיניה", "משום", "דאיכא", "למיפרך", "מה", "למצה", "שכן", "נוהגת", "בנשים", "כבאנשים:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 2).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 33).take 6 = ["חמשה", "עשר", "חמשה", "עשר", "מחג", "הסוכות"] ∧
     (words.drop 39).take 12 = ["מה", "להלן", "מכשיריה", "דוחין", "את", "השבת", "אף", "כאן", "מכשיריה", "דוחין", "את", "השבת"]) ∧
    (hits.length = 3 ∧ (hits.filter (· > 37)).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 6 = ["אי", "מסוכה", "שכן", "נוהגת", "בלילות", "כבימים"] ∧
     (words.drop 61).take 6 = ["מה", "למצה", "שכן", "נוהגת", "בנשים", "כבאנשים:"]) ∧
    (29 < (hits.drop 1).headD 0 ∧ hits.reverse.headD 0 < 65) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EliezerFifteenthBridge
