import VerifiedTalmud.Catalog
/-! 1:2:9. The proof text locates Pharaoh’s birthday on the third day. Count inclusively from an arbitrary first day, without treating this as a date in a month. The heading identifies the birthday of a king. With Pharaoh taken as the king, the example turns on the occasion being a birthday. The date alone does not establish it. -/
namespace Talmud.PharaohsBirthdayOnTheThirdDay
open Catalog

def words : List String := ["יוֹם", "גֵּינִיסִיָּא", "שֶׁל", "מְלָכִים.", "וַיְהִי", "בַּיּוֹם", "הַשְּׁלִישִׁי", "יוֹם", "הֻלֶּדֶת", "אֶת", "פַּרְעֹה."]

abbrev third988 (first : Nat) := first + 2
abbrev royal988 (king birthday : Bool) := king && birthday

def inPassage (p : Person) : Bool :=
  if p = «pharaoh» then decide ((words.drop 10).take 1 = ["פַּרְעֹה."]) else
  false

theorem textualCase (a d : Nat) :
    (inPassage «pharaoh» = true ∧
     (words.drop 4).take 7 = ["וַיְהִי", "בַּיּוֹם", "הַשְּׁלִישִׁי", "יוֹם", "הֻלֶּדֶת", "אֶת", "פַּרְעֹה."]) ∧
    (third988 a = d ↔ a < d ∧ d - a = 2) := by
  refine ⟨by decide, ?_⟩
  unfold third988
  omega

theorem consequence (b : Bool) :
    (inPassage «pharaoh» = true ∧
     (words.drop 0).take 4 = ["יוֹם", "גֵּינִיסִיָּא", "שֶׁל", "מְלָכִים."]) ∧
    (royal988 true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PharaohsBirthdayOnTheThirdDay
