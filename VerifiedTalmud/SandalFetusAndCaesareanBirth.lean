import VerifiedTalmud.Catalog
/-! 26a:4–5. The flags mark that the full child was born by caesarean section and that the sandal came through the womb. Then the offering is brought for the sandal. The flags mark that we follow Rabbi Shimon and that the child was born by caesarean section. For him that is a full birth. Rabbi Shimon of the Mishnah is taken to be Rabbi Shimon bar Yoḥai. -/
namespace Talmud.SandalFetusAndCaesareanBirth
open Catalog

def paragraph4 : List String := ["שאם", "תלד", "ולד", "דרך", "דופן", "וסנדל", "דרך", "רחם", "דמייתא", "קרבן", "אסנדל"]
def paragraph5 : List String := ["ולרבי", "שמעון", "דאמר", "יוצא", "דרך", "דופן", "ולד", "מעליא", "הוא", "מאי", "איכא", "למימר"]

def words : List String := paragraph4 ++ paragraph5
abbrev offeringForSandal (caesareanChild sandalViaWomb : Bool) : Bool := caesareanChild && sandalViaWomb
abbrev caesareanFullChild (shimonView caesarean : Bool) : Bool := shimonView && caesarean

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 1 = ["שמעון"]) else
  false

theorem textualCase (c s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 3 = ["דמייתא", "קרבן", "אסנדל"]) ∧
    (offeringForSandal c s = true ↔ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence (s c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 6 = ["יוצא", "דרך", "דופן", "ולד", "מעליא", "הוא"]) ∧
    (caesareanFullChild s c = true ↔ s = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.SandalFetusAndCaesareanBirth
