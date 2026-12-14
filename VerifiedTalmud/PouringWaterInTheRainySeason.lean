import VerifiedTalmud.Catalog
/-! 88b:14–15. The first flag says it is the rainy season; the second that the courtyard has a pit. In the rainy season he pours freely, since, as Rava explains, he does not mind the water being absorbed on the spot. The first flag says the owner wants the water absorbed; the second that the water is poured into a drainage ditch. There he wants it absorbed, yet the mishna forbids pouring. -/
namespace Talmud.PouringWaterInTheRainySeason
open Catalog

def paragraph14 : List String := ["תנא", "במה", "דברים", "אמורים", "בימות", "החמה", "אבל", "בימות", "הגשמים", "שופך", "ושונה", "ואינו", "נמנע", "מ\"ט", "אמר", "רבא", "אדם", "רוצה", "שיבלעו", "מים", "במקומן"]
def paragraph15 : List String := ["אמר", "ליה", "אביי", "והרי", "שופכין", "דאדם", "רוצה", "שיבלעו", "וקתני", "לא", "ישפוך"]

def words : List String := paragraph14 ++ paragraph15
abbrev mayPour (rainySeason hasPit : Bool) : Bool := rainySeason || hasPit
abbrev mishnaAllows (wantsAbsorbed isDrainageDitch : Bool) : Bool := !isDrainageDitch

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 3 = ["אמר", "רבא", "אדם"]) else
  if p = «abaye» then decide ((words.drop 21).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 6 = ["בימות", "הגשמים", "שופך", "ושונה", "ואינו", "נמנע"]) ∧
    (mayPour true p = true ∧ mayPour false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 8 = ["והרי", "שופכין", "דאדם", "רוצה", "שיבלעו", "וקתני", "לא", "ישפוך"]) ∧
    (mishnaAllows w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.PouringWaterInTheRainySeason
