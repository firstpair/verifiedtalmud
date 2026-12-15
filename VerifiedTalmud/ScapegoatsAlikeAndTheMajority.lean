import VerifiedTalmud.Catalog
/-! 11a:17. The flags mark that the source is the scapegoat and that the majority there cannot be counted. He derives the rule from the scapegoat. The flags mark that the goats look alike and that they are of equal value. Both must hold for the goats to be equal. -/
namespace Talmud.ScapegoatsAlikeAndTheMajority
open Catalog

def words : List String := ["רב", "אחא", "בר", "יעקב", "אמר", "אתיא", "משעיר", "המשתלח", "דרחמנא", "אמר", "(ויקרא", "טז,", "ז)", "ולקח", "את", "שני", "השעירים", "שיהו", "שניהם", "שוים", "וליחוש"]

abbrev fromScapegoat (scapegoat unquantifiable : Bool) : Bool := scapegoat && unquantifiable
abbrev equalPair (lookAlike valueAlike : Bool) : Bool := lookAlike && valueAlike

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 1).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase (s u : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 5).take 3 = ["אתיא", "משעיר", "המשתלח"]) ∧
    (fromScapegoat s u = true → s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases u <;> decide

theorem consequence (l v : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 17).take 3 = ["שיהו", "שניהם", "שוים"]) ∧
    (equalPair l v = true ↔ l = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases v <;> decide

end Talmud.ScapegoatsAlikeAndTheMajority
