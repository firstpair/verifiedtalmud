import VerifiedTalmud.Catalog
/-! 9b:2–4. Uncertain impurity in the public domain is pure, while uncertainly exposed water is forbidden because of danger. The flags mark a danger and an uncertainty arising in the public domain. The leniency for impurity in the public domain is a tradition learned from the sota, whose case concerns a private domain; outside it doubt is treated stringently. -/
namespace Talmud.DangerUnlikeProhibition
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "מי", "קא", "מדמית", "איסורא", "לסכנתא", "סכנה", "שאני", "א\"ל", "רבא", "מאי", "שנא", "ספק", "סכנתא", "לחומרא", "ספק", "איסורא", "נמי", "לחומרא"]
def paragraph3 : List String := ["א\"ל", "אביי", "ולא", "שאני", "בין", "איסורא", "לסכנתא", "והא", "אילו", "ספק", "טומאה", "ברה\"ר", "ספיקו", "טהור", "ואילו", "ספק", "מים", "מגולין", "אסורין"]
def paragraph4 : List String := ["א\"ל", "התם", "הלכתא", "גמירי", "לה", "מסוטה", "מה", "סוטה", "ברה\"י", "אף", "טומאה", "ברה\"י"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev forbidden (isDanger inPublicDomain : Bool) : Bool := isDanger || !inPublicDomain

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 21).take 1 = ["אביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 32).take 7 = ["ספיקו", "טהור", "ואילו", "ספק", "מים", "מגולין", "אסורין"]) ∧
    (forbidden true p = true ∧ forbidden false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 40).take 5 = ["התם", "הלכתא", "גמירי", "לה", "מסוטה"]) ∧
    (forbidden false false = true ∧ (forbidden d p = false ↔ d = false ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

end Talmud.DangerUnlikeProhibition
