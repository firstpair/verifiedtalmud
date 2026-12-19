import VerifiedTalmud.Catalog
/-! 32b:11–12. Take the ordinary four priestly garments. At this stage of undressing those who did not win, the attendants leave just the trousers on them. The three kav measure describes the outer spoon. The bowl is heaped. Even approximating fit by volume alone and measuring whole kav, different positive capacities fit, so no unique inner measure follows. -/
namespace Talmud.GarmentStorageAndTheIncenseSpoon
open Catalog

def paragraph11 : List String := ["ג", "מסרום", "לחזנים", "היו", "מפשיטין", "אותם", "את", "בגדיהם", "ולא", "היו", "מניחין", "עליהם", "אלא", "מכנסים", "בלבד", "וחלונות", "היו", "שם", "וכתוב", "עליהם", "תשמיש", "הכלים:"]
def paragraph12 : List String := ["ד", "מי", "שזכה", "בקטרת", "הי'", "נוטל", "את", "הכף", "והכף", "דומה", "לתרקב", "גדול", "של", "זהב", "מחזקת", "שלשה", "קבין", "והבזך", "היה", "בתוכו"]

def words : List String := paragraph11 ++ paragraph12
def context33ap1 : List String := ["מלא", "וגדוש", "קטרת", "וכסוי", "היה", "לו", "וכמין", "מטוטלת", "היה", "עליו", "מלמעלן:"]
inductive Garment where
  | trousers | tunic | sash | headdress
  deriving DecidableEq
def returned (g : Garment) := g != .trousers
def fits (innerVolume : Nat) := innerVolume ≤ 3

theorem textualCase (g : Garment) :
    ((words.drop 3).take 12 = ["היו", "מפשיטין", "אותם", "את", "בגדיהם", "ולא", "היו", "מניחין", "עליהם", "אלא", "מכנסים", "בלבד"] ∧
     (words.drop 15).take 7 = ["וחלונות", "היו", "שם", "וכתוב", "עליהם", "תשמיש", "הכלים:"]) ∧
    (returned g = false ↔ g = .trousers) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (v : Nat) :
    ((words.drop 23).take 3 = ["מי", "שזכה", "בקטרת"] ∧
     (words.drop 30).take 12 = ["והכף", "דומה", "לתרקב", "גדול", "של", "זהב", "מחזקת", "שלשה", "קבין", "והבזך", "היה", "בתוכו"]) ∧
    (((context33ap1.drop 0).take 6 = ["מלא", "וגדוש", "קטרת", "וכסוי", "היה", "לו"]) ∧ ((fits v → v < 4) ∧ fits 1 ∧ fits 2 ∧ (1 : Nat) ≠ 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold fits
  omega

end Talmud.GarmentStorageAndTheIncenseSpoon
