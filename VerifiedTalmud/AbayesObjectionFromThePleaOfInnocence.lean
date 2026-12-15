import VerifiedTalmud.Catalog
/-! 9a:12. Abaye challenges Rava from the plea in Genesis. Represent the inference from apparent silence separately from actual innocence. The passage counts the instruction as a response. This defeats the silence premise without independently deciding culpability. -/
namespace Talmud.AbayesObjectionFromThePleaOfInnocence
open Catalog

def words : List String := ["איתיביה", "אביי", "לרבא", "(בראשית", "כ,", "ד)", "הגוי", "גם", "צדיק", "תהרוג", "התם", "כדקא", "מהדרי", "עלויה", "(בראשית", "כ,", "ז)", "ועתה", "השב", "אשת", "האיש", "כי", "נביא", "הוא"]

abbrev unanswered (plea reply : Bool) := plea && !reply

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 2).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["איתיביה", "אביי", "לרבא"] ∧
     (words.drop 6).take 4 = ["הגוי", "גם", "צדיק", "תהרוג"]) ∧
    (unanswered true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 4 = ["התם", "כדקא", "מהדרי", "עלויה"] ∧
     (words.drop 17).take 7 = ["ועתה", "השב", "אשת", "האיש", "כי", "נביא", "הוא"]) ∧
    (unanswered p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AbayesObjectionFromThePleaOfInnocence
