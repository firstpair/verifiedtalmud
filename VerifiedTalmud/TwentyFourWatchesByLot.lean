import VerifiedTalmud.Catalog
/-! 27b:1–2. Each of the four watches that returned, Jedaiah, Harim, Pashhur and Immer, took its own lot and those of five fellows, six in all: 4 × 6 = 24. For n returning watches taking six lots each, 6n lots are filled. The watch heads have no catalog entries. Even if the head watch, Jehoiarib, returned, Jedaiah would not be displaced: Jedaiah stays primary and Jehoiarib subordinate. The first flag marks Jedaiah; the second Jehoiarib’s return. -/
namespace Talmud.TwentyFourWatchesByLot
open Catalog

def paragraph1 : List String := ["וחלקום", "והעמידום", "על", "עשרים", "וארבעה", "בללום", "ונתנום", "בקלפי", "בא", "ידעיה", "ונטל", "חלקו", "וחלק", "חבריו", "שש", "בא", "[חרים]", "ונטל", "חלקו", "וחלק", "חבריו", "שש", "וכן", "פשחור", "וכן", "אימר"]
def paragraph2 : List String := ["וכן", "התנו", "נביאים", "שביניהם", "שאפי'", "(יהוידיב)", "ראש", "משמרת", "עולה", "לא", "ידחה", "ידעיה", "ממקומו", "אלא", "ידעיה", "עיקר", "(ויהוידיב)", "טפל", "לו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev watches (returned share : Nat) : Nat := returned * share
abbrev keepsPlace (jedaiah : Bool) (jehoiaribReturns : Bool) := jedaiah || !jehoiaribReturns

theorem textualCase (n : Nat) :
    ((words.drop 8).take 7 = ["בא", "ידעיה", "ונטל", "חלקו", "וחלק", "חבריו", "שש"]) ∧
    (watches 4 6 = 24 ∧ watches n 6 = 6 * n) := by
  refine ⟨by decide, ?_⟩
  unfold watches
  omega

theorem consequence (r : Bool) :
    ((words.drop 30).take 9 = ["שאפי'", "(יהוידיב)", "ראש", "משמרת", "עולה", "לא", "ידחה", "ידעיה", "ממקומו"]) ∧
    (keepsPlace true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwentyFourWatchesByLot
