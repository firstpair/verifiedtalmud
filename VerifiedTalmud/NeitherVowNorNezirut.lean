import VerifiedTalmud.Catalog
/-! 2:1:6. View 0 is the House of Shammai: once the words were said, he is bound by a vow and is a nazir. The Houses are schools, not catalog persons. View 1 is the House of Hillel: he is neither bound by a vow nor a nazir, whatever he said. -/
namespace Talmud.NeitherVowNorNezirut
open Catalog

def words : List String := ["בֵּית", "שַׁמַּי", "אוֹמְרִים.", "נָדוּר", "וְנָזוּר.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "אֵינוֹ", "נָדוּר", "וְאֵינוֹ", "נָזוּר."]

abbrev bound (view : Nat) (saidTheWords : Bool) : Bool := decide (view = 0) && saidTheWords

theorem textualCase (w : Bool) :
    ((words.drop 0).take 2 = ["בֵּית", "שַׁמַּי"]) ∧
    (bound 0 w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 5).take 2 = ["וּבֵית", "הִלֵּל"]) ∧
    (bound 1 w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.NeitherVowNorNezirut
