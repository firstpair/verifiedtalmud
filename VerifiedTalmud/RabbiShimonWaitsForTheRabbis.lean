import VerifiedTalmud.Catalog
/-! 18b:9–10. Rabbi Shimon (bar Yoḥai, the Tanna of the mishna) could have disputed the first clause, but waited until the Rabbis finished; the number is the clause. A single brother who died before another was born; or two brothers where the levir neither performed levirate marriage nor died. The number counts brothers. -/
namespace Talmud.RabbiShimonWaitsForTheRabbis
open Catalog

def paragraph9 : List String := ["ותנא", "רישא", "להודיעך", "כחו", "דר\"ש", "ותנא", "סיפא", "להודיעך", "כחן", "דרבנן", "ובדין", "הוא", "דנפלוג", "ר\"ש", "ברישא", "אלא", "נטר", "להו", "לרבנן", "עד", "דמסיימי", "למילתייהו", "והדר", "פליג", "עלייהו"]
def paragraph10 : List String := ["אלא", "אשת", "אחיו", "שלא", "היה", "בעולמו", "לר\"ש", "היכי", "משכחת", "לה", "בחד", "אחא", "ומית", "ונולד", "לו", "אח", "אי", "נמי", "בתרי", "ולא", "יבם", "ולא", "מית"]

def words : List String := paragraph9 ++ paragraph10
abbrev disputesAt (shimonWaited : Bool) (clause : Nat) : Bool := if shimonWaited then clause = 2 else clause ≥ 1
abbrev nonCoexisting (brothers : Nat) (yibbumDone died : Bool) : Bool := brothers = 1 || (brothers = 2 && !yibbumDone && !died)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 1 = ["דר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 7 = ["אלא", "נטר", "להו", "לרבנן", "עד", "דמסיימי", "למילתייהו"]) ∧
    (disputesAt true 1 = false ∧ disputesAt true 2 = true ∧ disputesAt false 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 35).take 6 = ["בחד", "אחא", "ומית", "ונולד", "לו", "אח"]) ∧
    (nonCoexisting 1 false true = true ∧ nonCoexisting 2 false false = true ∧ nonCoexisting 2 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiShimonWaitsForTheRabbis
