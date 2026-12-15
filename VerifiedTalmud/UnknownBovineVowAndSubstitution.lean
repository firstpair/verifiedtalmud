import VerifiedTalmud.Catalog
/-! 107b:9–10. The lost specification is either a bull or a calf. Compare allowing and disallowing upward substitution. Assume the smaller animal cannot discharge the larger vow either. Require coverage of both possible specifications. -/
namespace Talmud.UnknownBovineVowAndSubstitution
open Catalog

def paragraph9 : List String := ["פירשתי", "מן", "הבקר", "ואיני", "יודע", "מה", "פירשתי", "יביא", "פר", "ועגל:", "אמאי", "וליתי", "פר", "ממה", "נפשך"]
def paragraph10 : List String := ["הא", "מני", "רבי", "היא", "דאמר", "קטן", "והביא", "גדול", "לא", "יצא"]

def words : List String := paragraph9 ++ paragraph10
abbrev fulfills (allowLarger promisedCalf bull calf : Bool) := if promisedCalf then calf || (allowLarger && bull) else bull
abbrev coversBoth (allowLarger bull calf : Bool) := fulfills allowLarger true bull calf && fulfills allowLarger false bull calf

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 17).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 15 = ["פירשתי", "מן", "הבקר", "ואיני", "יודע", "מה", "פירשתי", "יביא", "פר", "ועגל:", "אמאי", "וליתי", "פר", "ממה", "נפשך"]) ∧
    (coversBoth true true false = true ∧ coversBoth false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b c : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 15).take 10 = ["הא", "מני", "רבי", "היא", "דאמר", "קטן", "והביא", "גדול", "לא", "יצא"]) ∧
    (coversBoth false b c = true ↔ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.UnknownBovineVowAndSubstitution
