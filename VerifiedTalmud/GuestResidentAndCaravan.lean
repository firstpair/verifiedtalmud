import VerifiedTalmud.Catalog
/-! 1:4:5. For an individual outside a caravan the passage distinguishes a local resident from a guest. Ordinary caravan travel accounts for the destination. Only the guest gains permission in this comparison. -/
namespace Talmud.GuestResidentAndCaravan
open Catalog

def words : List String := ["מָהוּ", "לֵילֵךְ", "לָשָׁם.", "אִם", "הָיָה", "אַכְסְנַאי", "אָסוּר.", "בֶּן", "עִיר", "מוּתָּר.", "שְׁיָירָה", "מוּתָּר.", "שֶׁכֵּן", "דֶּרֶךְ", "שְׁיָירָה", "לֵילֵךְ", "בְּכָל", "מָקוֹם."]

abbrev travel356 (resident caravan : Bool) := resident || caravan

theorem textualCase (r : Bool) :
    ((words.drop 3).take 7 = ["אִם", "הָיָה", "אַכְסְנַאי", "אָסוּר.", "בֶּן", "עִיר", "מוּתָּר."]) ∧
    (travel356 r false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 10).take 8 = ["שְׁיָירָה", "מוּתָּר.", "שֶׁכֵּן", "דֶּרֶךְ", "שְׁיָירָה", "לֵילֵךְ", "בְּכָל", "מָקוֹם."]) ∧
    (travel356 r true ≠ travel356 r false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.GuestResidentAndCaravan
