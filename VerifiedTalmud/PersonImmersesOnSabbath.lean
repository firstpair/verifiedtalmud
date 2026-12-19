import VerifiedTalmud.Catalog
/-! 2:2:4. Sabbath. Immerses. -/
namespace Talmud.PersonImmersesOnSabbath
open Catalog

def words : List String := ["וְאָדָם", "בַּשַּׁבָּת.", "שֶׁכֵּן", "אָדָם", "טוֹבֵל", "לָקֶירוּיוֹ", "בַשַּׁבָּת."]

abbrev immerse5451 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["וְאָדָם", "בַּשַּׁבָּת."]) ∧
    (immerse5451 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["שֶׁכֵּן", "אָדָם", "טוֹבֵל", "לָקֶירוּיוֹ", "בַשַּׁבָּת."]) ∧
    (immerse5451 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PersonImmersesOnSabbath
