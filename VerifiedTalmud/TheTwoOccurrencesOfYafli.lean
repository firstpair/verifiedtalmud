import VerifiedTalmud.Catalog
/-! 62a:11–12. Against the opening claim that dissolution lacks support, Eliezer points to two occurrences of the verb in the quoted verses. One use binds through a vow and the other supports release. The two distinct functions match the occurrence count. -/
namespace Talmud.TheTwoOccurrencesOfYafli
open Catalog

def paragraph11 : List String := ["אלא", "מיבעי", "ליה", "לכדתניא", "היתר", "נדרים", "פורחין", "באויר", "ואין", "להן", "על", "מה", "שיסמוכו"]
def paragraph12 : List String := ["רבי", "אליעזר", "אומר", "יש", "להם", "על", "מה", "שיסמוכו", "שנא'", "(ויקרא", "כז,", "ב)", "איש", "כי", "יפליא", "(במדבר", "ו,", "ב)", "כי", "יפליא", "שתי", "פעמים", "אחד", "הפלאה", "לאיסור", "ואחד", "הפלאה", "להיתר:"]

def words : List String := paragraph11 ++ paragraph12
inductive Use where | binding | release deriving DecidableEq
abbrev uses := [Use.binding,.release]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 13).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 4 = ["היתר", "נדרים", "פורחין", "באויר"] ∧
     (words.drop 13).take 8 = ["רבי", "אליעזר", "אומר", "יש", "להם", "על", "מה", "שיסמוכו"]) ∧
    (words.count "יפליא" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 33).take 8 = ["שתי", "פעמים", "אחד", "הפלאה", "לאיסור", "ואחד", "הפלאה", "להיתר:"]) ∧
    (uses.Nodup ∧ uses.length = words.count "יפליא" ∧ Use.release ∈ uses) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoOccurrencesOfYafli
