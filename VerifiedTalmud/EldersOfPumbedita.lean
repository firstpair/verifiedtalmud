import VerifiedTalmud.Catalog
/-! 79b:12–14. Rava counts two rulings and Rav Ḥaviva adds one. Heights are in handbreadths. The requirement is one handbreadth. -/
namespace Talmud.EldersOfPumbedita
open Catalog

def paragraph12 : List String := ["גמ׳", "אמר", "רב", "יהודה", "חבית", "של", "שיתופי", "מבואות", "צריך", "להגביה", "מן", "הקרקע", "טפח"]
def paragraph13 : List String := ["אמר", "רבא", "הני", "תרתי", "מילי", "סבי", "דפומבדיתא", "אמרינהו", "חדא", "הא", "אידך", "המקדש", "אם", "טעם", "מלא", "לוגמיו", "יצא", "ואם", "לאו", "לא", "יצא"]
def paragraph14 : List String := ["אמר", "רב", "חביבא", "הא", "נמי", "סבי", "דפומבדיתא", "אמרינהו", "דאמר", "רב", "יהודה", "אמר", "שמואל", "עושין", "מדורה", "לחיה", "בשבת"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14


def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 4 = ["אמר", "רב", "יהודה", "חבית"]) else
  if p = «rava» then decide ((words.drop 14).take 1 = ["רבא"]) else
  if p = «rav-haviva» then decide ((words.drop 36).take 1 = ["חביבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 46).take 1 = ["שמואל"]) else
  false

theorem textualCase (two added : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-haviva» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 6 = ["הני", "תרתי", "מילי", "סבי", "דפומבדיתא", "אמרינהו"]) ∧
    (two = 2 → added = 1 → two + added = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (need h : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-haviva» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 5 = ["צריך", "להגביה", "מן", "הקרקע", "טפח"]) ∧
    (need = 1 → need ≤ h → 1 ≤ h) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EldersOfPumbedita
