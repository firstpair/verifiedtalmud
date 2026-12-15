import VerifiedTalmud.Catalog
/-! 47b:9–10. Rabbi Yannai: if they were recognized and later mixed up, each authorizes the other. The flags mark recognition at first and a later mix-up. Then they do not, since neither ever had a known right. -/
namespace Talmud.AuthorizationsWhenFirstRecognized
open Catalog

def paragraph9 : List String := ["מסייע", "ליה", "לרבי", "ינאי", "דא\"ר", "ינאי", "הוכרו", "ולבסוף", "נתערבו", "כותבין", "הרשאה", "זה", "לזה"]
def paragraph10 : List String := ["לא", "הוכרו", "ובסוף", "נתערבו", "אין", "כותבין", "הרשאה", "זה", "לזה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev writeAuthorization (recognizedFirst mixedLater : Bool) : Bool := recognizedFirst && mixedLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 2).take 2 = ["לרבי", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 6).take 7 = ["הוכרו", "ולבסוף", "נתערבו", "כותבין", "הרשאה", "זה", "לזה"]) ∧
    (writeAuthorization true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 13).take 6 = ["לא", "הוכרו", "ובסוף", "נתערבו", "אין", "כותבין"]) ∧
    (writeAuthorization false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AuthorizationsWhenFirstRecognized
