import VerifiedTalmud.Catalog
/-! 65b:8–9. Each listed ground occupies one token. Verify both the length and absence of repetitions in the supplied text. The two phases are separated by the end of the enumeration. The uncertainty clause is not an eighth ground. -/
namespace Talmud.SevenInvestigationGrounds
open Catalog

def paragraph8 : List String := ["מתני׳", "בשבעה", "דרכים", "בודקין", "את", "הזב", "עד", "שלא", "נזקק", "לזיבה", "במאכל", "ובמשתה", "במשא", "ובקפיצה", "ובחולי", "ובמראה", "ובהירהור"]
def paragraph9 : List String := ["משנזקק", "לזיבה", "אין", "בודקין", "אותו", "אונסו", "וספיקו", "ושכבת", "זרעו", "טמאים", "שרגלים", "לדבר"]

def words : List String := paragraph8 ++ paragraph9
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def grounds := (words.drop 10).take 7

theorem textualCase  :
    ((words.drop 1).take 5 = ["בשבעה", "דרכים", "בודקין", "את", "הזב"] ∧
     (words.drop 10).take 7 = ["במאכל", "ובמשתה", "במשא", "ובקפיצה", "ובחולי", "ובמראה", "ובהירהור"]) ∧
    (grounds.length = 7 ∧ grounds.eraseDups.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["עד", "שלא", "נזקק", "לזיבה"] ∧
     (words.drop 17).take 5 = ["משנזקק", "לזיבה", "אין", "בודקין", "אותו"]) ∧
    (10 + grounds.length = 17 ∧ 17 < 22) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenInvestigationGrounds
