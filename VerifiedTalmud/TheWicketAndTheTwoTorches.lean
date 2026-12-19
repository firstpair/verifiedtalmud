import VerifiedTalmud.Catalog
/-! 28a:11. Assign a separate ordered event to opening the wicket, entry of the key holder, and following entry of the priests. Strict precedence forces at least two steps from opening to the last event. The next paragraph divides the priests into two groups. If each has a torch of its own and all two torches are allocated, only one distribution works. The text does not specify this allocation. -/
namespace Talmud.TheWicketAndTheTwoTorches
open Catalog

def words : List String := ["מתני׳", "נטל", "את", "המפתח", "ופתח", "את", "הפשפש", "ונכנס", "מבית", "המוקד", "לעזרה", "ונכנסו", "הכהנים", "אחריו", "ושתי", "אבוקות", "של", "אור", "בידם"]

def context28ap12 : List String := ["נחלקו", "לשתי", "כיתות", "אלו", "מהלכין", "באכסדרה", "דרך", "מזרח", "ואלו", "מהלכין", "באכסדרה", "דרך", "מערב", "היו", "בודקין", "והולכים", "עד", "שמגיעים", "למקום", "עושה", "חביתים", "הגיעו", "אלו", "ואלו", "אמרו", "שלום", "הכל", "שלום", "העמידו", "עושה", "חביתים", "לעשות", "חביתים"]
def admissible (openAt first follower : Nat) := openAt < first ∧ first < follower

theorem textualCase (a b c : Nat) :
    ((words.drop 1).take 6 = ["נטל", "את", "המפתח", "ופתח", "את", "הפשפש"] ∧
     (words.drop 7).take 7 = ["ונכנס", "מבית", "המוקד", "לעזרה", "ונכנסו", "הכהנים", "אחריו"]) ∧
    (admissible a b c → a+2 ≤ c) := by
  refine ⟨by decide, ?_⟩
  unfold admissible
  omega

theorem consequence (east west : Nat) :
    ((words.drop 14).take 5 = ["ושתי", "אבוקות", "של", "אור", "בידם"]) ∧
    (((context28ap12.drop 0).take 3 = ["נחלקו", "לשתי", "כיתות"]) ∧ (east+west=2 → (0<east ∧ 0<west ↔ east=1 ∧ west=1))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheWicketAndTheTwoTorches
