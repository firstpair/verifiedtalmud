import VerifiedTalmud.Catalog
/-! 79b:1. The first flag says the blood stood fit to be sprinkled, the second that it was sprinkled. Blood fit to be sprinkled counts as sprinkled. Rabbi Elazar son of Rabbi Shimon is rabbi-elazar-b-shimon. Same flags. He follows his father, Rabbi Shimon (not named in this paragraph); without fitness only actual sprinkling counts. -/
namespace Talmud.ElazarSonOfShimonOnBloodFitToSprinkle
open Catalog

def words : List String := ["ור'", "אלעזר", "ברבי", "שמעון", "סבר", "לה", "כוותיה", "דאבוה", "דאמר", "כל", "העומד", "לזרוק", "כזרוק", "דמי"]

abbrev countsSprinkled (fitToSprinkle actuallySprinkled : Bool) : Bool := fitToSprinkle || actuallySprinkled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 0).take 4 = ["ור'", "אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 9).take 5 = ["כל", "העומד", "לזרוק", "כזרוק", "דמי"]) ∧
    (countsSprinkled true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 4).take 4 = ["סבר", "לה", "כוותיה", "דאבוה"]) ∧
    (countsSprinkled false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ElazarSonOfShimonOnBloodFitToSprinkle
