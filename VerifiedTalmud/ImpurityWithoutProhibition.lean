import VerifiedTalmud.Catalog
/-! 2:3:4. The flags say whether prohibition and impurity apply. Impurity without prohibition. -/
namespace Talmud.ImpurityWithoutProhibition
open Catalog

def words : List String := ["עַד", "כְדוֹן", "דָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "אִיסּוּר", "וְטוּמְאָה.", "יֵשׁ", "בּוֹ", "טוּמְאָה", "וְאֵין", "בּוֹ", "אִיסּוּר", "מָהוּ."]

abbrev asked2821 (prohibition impurity : Bool) : Bool := impurity && !prohibition

theorem textualCase  :
    ((words.drop 0).take 7 = ["עַד", "כְדוֹן", "דָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "אִיסּוּר", "וְטוּמְאָה."]) ∧
    (asked2821 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 7 = ["יֵשׁ", "בּוֹ", "טוּמְאָה", "וְאֵין", "בּוֹ", "אִיסּוּר", "מָהוּ."]) ∧
    (asked2821 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurityWithoutProhibition
