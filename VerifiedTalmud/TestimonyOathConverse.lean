import VerifiedTalmud.Catalog
/-! 25b:10. A true flag means the converse form of the oath could also create liability. Abaye says Rav concedes exemption here because the converse form is excluded. -/
namespace Talmud.TestimonyOathConverse
open Catalog

def words : List String := ["אמר", "אביי", "ומודה", "רב", "באומר", "לחבירו", "שבועה", "שאני", "יודע", "לך", "עדות", "ואשתכח", "דלא", "ידע", "ליה", "דפטור", "הואיל", "וליתיה", "בכלל", "שאיני", "יודע", "לך", "עדות"]

abbrev liable (hasConverse : Bool) := hasConverse

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav» then decide ((words.drop 2).take 2 = ["ומודה", "רב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 7 = ["הואיל", "וליתיה", "בכלל", "שאיני", "יודע", "לך", "עדות"]) ∧
    (liable c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 5 = ["שבועה", "שאני", "יודע", "לך", "עדות"]) ∧
    (liable false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TestimonyOathConverse
