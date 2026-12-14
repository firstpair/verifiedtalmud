import VerifiedTalmud.Catalog
/-! 15b:14–15. Rabbi Yehoshua permits burning teruma of uncertain status with impure teruma, not pure with impure. The flags mark Rabbi Yehoshua’s leniency and a pairing of pure with impure. Rabbi Meir is cited only by an abbreviation here and is left unnamed. The Gemara objects that the inference is sound; in the model the leniency holds exactly for uncertain with impure teruma under Rabbi Yehoshua. -/
namespace Talmud.SuspendedAndImpureBurnedTogether
open Catalog

def paragraph14 : List String := ["אי", "הכי", "מאי", "מודה", "הכי", "קא\"ל", "ר'", "יוסי", "לר\"מ", "אפי'", "לר'", "יהושע", "דמיקל", "כי", "מיקל", "בתלויה", "וטמאה", "אבל", "בטהורה", "וטמאה", "לא"]
def paragraph15 : List String := ["אי", "הכי", "אמאי", "אינה", "היא", "המדה", "מדה", "ומדה", "היא"]

def words : List String := paragraph14 ++ paragraph15
abbrev burnTogether (yehoshuaLenient pureWithImpure : Bool) : Bool := yehoshuaLenient && !pureWithImpure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 1 = ["יוסי"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 11).take 1 = ["יהושע"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 13).take 8 = ["כי", "מיקל", "בתלויה", "וטמאה", "אבל", "בטהורה", "וטמאה", "לא"]) ∧
    (burnTogether true false = true ∧ burnTogether y true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (l p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 27).take 3 = ["מדה", "ומדה", "היא"]) ∧
    (burnTogether l p = true ↔ l = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

end Talmud.SuspendedAndImpureBurnedTogether
