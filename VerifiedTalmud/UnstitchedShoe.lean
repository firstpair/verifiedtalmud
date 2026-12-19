import VerifiedTalmud.Catalog
/-! 15a:5. Not. Pins. -/
namespace Talmud.UnstitchedShoe
open Catalog

def words : List String := ["ולא", "מנעל", "שאינו", "תפור:", "פשיטא", "לא", "נצרכא", "דאע\"ג", "דנקיט", "בסיכי:"]

abbrev forbidden5096 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ולא", "מנעל", "שאינו", "תפור:"]) ∧
    (forbidden5096 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["לא", "נצרכא", "דאע\"ג", "דנקיט", "בסיכי:"]) ∧
    (forbidden5096 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnstitchedShoe
