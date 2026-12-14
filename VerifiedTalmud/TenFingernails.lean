import VerifiedTalmud.Catalog
/-! 18a:10. Two hands with the same number of nails. The Rav Huna who transmits this from Rava is not identified here. The flag records immediate withdrawal. -/
namespace Talmud.TenFingernails
open Catalog

def words : List String := ["אמר", "מר", "פירש", "מיד", "חייב", "היכי", "עביד", "אמר", "רב", "הונא", "משמיה", "דרבא", "נועץ", "עשר", "צפרניו", "בקרקע", "עד", "שימות", "וטוביה"]

abbrev liable (withdrewAtOnce : Bool) := withdrewAtOnce

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 4 = ["נועץ", "עשר", "צפרניו", "בקרקע"]) ∧
    (2*h = 10 → h = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 3 = ["פירש", "מיד", "חייב"]) ∧
    (liable w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TenFingernails
