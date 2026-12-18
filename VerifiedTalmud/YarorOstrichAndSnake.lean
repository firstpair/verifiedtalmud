import VerifiedTalmud.Catalog
/-! 8:4:4. Use the two legal categories in this passage. Leave the species behind the term yaror untranslated. Test all ordered pairs of distinct examples for the shared classification. -/
namespace Talmud.YarorOstrichAndSnake
open Catalog

def words : List String := ["הַיָּרוֹרוֹת", "וְהַנַּעֲמִית", "הֲרֵי", "הֵן", "כְּעוֹף", "לְכָל", "דָּבָר.", "וְהַנָּחָשׁ", "הֲרֵי", "הוּא", "כְּחַיָּה."]

inductive Animal1793 where | yaror | ostrich | snake deriving DecidableEq
open Animal1793
inductive Kind1793 where | bird | wild deriving DecidableEq
abbrev kind1793 : Animal1793 → Kind1793 | snake => .wild | _ => .bird

theorem textualCase (a : Animal1793) :
    ((words.drop 0).take 7 = ["הַיָּרוֹרוֹת", "וְהַנַּעֲמִית", "הֲרֵי", "הֵן", "כְּעוֹף", "לְכָל", "דָּבָר."] ∧
     (words.drop 7).take 4 = ["וְהַנָּחָשׁ", "הֲרֵי", "הוּא", "כְּחַיָּה."]) ∧
    (kind1793 a = kind1793 ostrich ↔ a = yaror ∨ a = ostrich) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Animal1793) :
    ((words.drop 0).take 7 = ["הַיָּרוֹרוֹת", "וְהַנַּעֲמִית", "הֲרֵי", "הֵן", "כְּעוֹף", "לְכָל", "דָּבָר."] ∧
     (words.drop 7).take 4 = ["וְהַנָּחָשׁ", "הֲרֵי", "הוּא", "כְּחַיָּה."]) ∧
    ((a ≠ b ∧ kind1793 a = kind1793 b) ↔ (a = yaror ∧ b = ostrich) ∨ (a = ostrich ∧ b = yaror)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YarorOstrichAndSnake
