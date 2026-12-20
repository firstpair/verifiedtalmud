import VerifiedTalmud.Catalog
/-! 56a:13, 56a:14. Compare only the shared festival offerings and the three additions in the two answers. The communal error bull and goats both fall to the scheduled watch. Kayiṣ here denotes supplementary offerings when the altar would be idle. In this restricted comparison those alone require the second expansion. -/
namespace Talmud.TheScheduledWatchAndTheAltar
open Catalog

def paragraph13 : List String := ["משמר", "שזמנו", "קבוע", "[וכו']", "ושאר", "קרבנות", "צבור:", "לאתויי", "מאי", "לאתויי", "פר", "העלם", "דבר", "של", "צבור", "ושעירי", "עבודת", "כוכבים:"]
def paragraph14 : List String := ["והוא", "מקריב", "את", "הכל", "לאתויי", "מאי", "לאתויי", "קייץ", "המזבח:"]
def words : List String := paragraph13 ++ paragraph14

inductive Offering where
  | festival | errorBull | idolatryGoats | summerGift
  deriving DecidableEq
def assigned : Offering → Bool
  | .festival => false
  | _ => true
def publicCases : Offering → Bool
  | .errorBull | .idolatryGoats => true
  | _ => false

theorem twoExtraCases (x : Offering) :
    ((words.drop 9).take 9 = ["לאתויי", "פר", "העלם", "דבר", "של", "צבור", "ושעירי", "עבודת", "כוכבים:"]) ∧
    (publicCases x = true → assigned x = true ∧ x ≠ .festival) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem lastInclusion (x : Offering) :
    ((words.drop 24).take 3 = ["לאתויי", "קייץ", "המזבח:"]) ∧
    (assigned x = true ∧ publicCases x = false ↔ x = .summerGift) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TheScheduledWatchAndTheAltar
