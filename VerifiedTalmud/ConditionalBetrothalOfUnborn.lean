import VerifiedTalmud.Catalog
/-! 62b:10. The flags record pregnancy and whether it is recognizable. This version reads Rabbi Ḥanina as speaking of a recognizable pregnancy. -/
namespace Talmud.ConditionalBetrothalOfUnborn
open Catalog

def words : List String := ["כמאן", "אזלא", "הא", "דתניא", "האומר", "לחבירו", "אם", "ילדה", "אשתך", "נקבה", "מקודשת", "לי", "לא", "אמר", "כלום", "ואמר", "רבי", "חנינא", "לא", "שנו", "אלא", "שאין", "אשתו", "מעוברת", "אבל", "אשתו", "מעוברת", "דבריו", "קיימים", "כמאן", "כשהוכר", "עוברה", "ודברי", "הכל"]

abbrev valid (pregnant visible : Bool) := pregnant && visible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 17).take 1 = ["חנינא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 18).take 11 = ["לא", "שנו", "אלא", "שאין", "אשתו", "מעוברת", "אבל", "אשתו", "מעוברת", "דבריו", "קיימים"]) ∧
    (valid false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (p v : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 30).take 4 = ["כשהוכר", "עוברה", "ודברי", "הכל"]) ∧
    (valid p v = true ↔ p = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases v <;> decide

end Talmud.ConditionalBetrothalOfUnborn
