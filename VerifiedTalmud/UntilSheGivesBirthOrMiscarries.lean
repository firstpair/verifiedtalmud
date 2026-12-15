import VerifiedTalmud.Catalog
/-! 1:3:6. Rebbi Yudan asks whether the rule lasts until she gives birth. The first flag marks a birth, the second a miscarriage; either one ends it. The answer is no: even a miscarriage ends it, not only a birth. The question is Rebbi Yudan’s. -/
namespace Talmud.UntilSheGivesBirthOrMiscarries
open Catalog

def words : List String := ["רִבִּי", "יוּדָן", "בָּעֵי.", "סוֹף", "דָּבָר", "עַד", "שֶׁתֵּלֵד.", "לֹא", "אֲפִילוּ", "הִפִּילָה."]

abbrev ends (birth miscarriage : Bool) : Bool := birth || miscarriage
abbrev askedBy (p : Person) : Bool := decide (p = «rabbi-yudan»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוּדָן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 3).take 4 = ["סוֹף", "דָּבָר", "עַד", "שֶׁתֵּלֵד."]) ∧
    (ends true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 7).take 3 = ["לֹא", "אֲפִילוּ", "הִפִּילָה."]) ∧
    (askedBy «rabbi-yudan» = true ∧ ends b true = true ∧ ends false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.UntilSheGivesBirthOrMiscarries
