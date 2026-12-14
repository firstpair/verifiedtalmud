import VerifiedTalmud.Catalog
/-! 105a:2. The flag records whether he informed the investor before making up the loss. Let c be the capital and l the loss in one unit. Subtraction is truncated at zero. -/
namespace Talmud.RestoredVentureLoss
open Catalog

def words : List String := ["ואמר", "רבא", "האי", "מאן", "דקביל", "עיסקא", "מן", "חבריה", "ופסיד", "טרח", "ומלייה", "ולא", "אודעיה", "לא", "מצי", "אמר", "ליה", "דרי", "מהיאך", "פסידא", "בהדאי", "משום", "דאמר", "ליה...", "להכי", "טרחת", "למליותיה", "כי", "היכי", "דלא", "ליקרו", "לך", "מפסיד", "עיסקי"]

abbrev mayDeduct (informed : Bool) := informed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["ולא", "אודעיה", "לא", "מצי", "אמר", "ליה"]) ∧
    (mayDeduct false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (l c : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 3 = ["ופסיד", "טרח", "ומלייה"]) ∧
    (l ≤ c → c - l + l = c) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RestoredVentureLoss
