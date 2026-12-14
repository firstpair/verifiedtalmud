import VerifiedTalmud.Catalog
/-! 140b:7. The first flag marks wealth. The other two record that vegetables whet the appetite and that better food is available. Each condition has its own stated reason. The model does not combine them. -/
namespace Talmud.ChisdaVegetableReasons
open Catalog

def words : List String := ["ואמר", "רב", "חסדא", "בר", "בי", "רב", "[דלא", "נפישא", "ליה", "ריפתא]", "לא", "ליכול", "ירקא", "משום", "דגריר", "ואמר", "רב", "חסדא", "אנא", "לא", "בעניותי", "אכלי", "ירקא", "ולא", "בעתירותי", "אכלי", "ירקא", "בעניותי", "משום", "דגריר", "בעתירותי", "דאמינא", "היכא", "דעייל", "ירקא", "ליעול", "בשרא", "וכוורי"]

abbrev avoids (rich whets better : Bool) := if rich then better else whets

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  false

theorem textualCase (w b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 27).take 3 = ["בעניותי", "משום", "דגריר"]) ∧
    (avoids false w b = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

theorem consequence (w b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 19).take 8 = ["לא", "בעניותי", "אכלי", "ירקא", "ולא", "בעתירותי", "אכלי", "ירקא"] ∧
     (words.drop 32).take 6 = ["היכא", "דעייל", "ירקא", "ליעול", "בשרא", "וכוורי"]) ∧
    (avoids true w b = b) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

end Talmud.ChisdaVegetableReasons
