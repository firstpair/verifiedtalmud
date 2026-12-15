import VerifiedTalmud.Catalog
/-! 64b:5–6. The flag says she reached the age, the number counts the nights until the wound heals. Beit Shammai give four nights; Beit Hillel, until the wound heals. Beit Shammai give the first night; Beit Hillel, until the end of Shabbat, four nights. -/
namespace Talmud.NightsGivenToAYoungBride
open Catalog

def paragraph5 : List String := ["מתני׳", "תינוקת", "שלא", "הגיע", "זמנה", "לראות", "וניסת", "ב\"ש", "אומרים", "נותנין", "לה", "ארבעה", "לילות", "בית", "הלל", "אומרים", "עד", "שתחיה", "המכה"]
def paragraph6 : List String := ["הגיע", "זמנה", "לראות", "וניסת", "ב\"ש", "אומרים", "נותנין", "לה", "לילה", "הראשון", "וב\"ה", "אומרים", "עד", "מוצאי", "שבת", "ארבע", "לילות"]

def words : List String := paragraph5 ++ paragraph6
abbrev bsNights (reachedAge : Bool) : Nat := if reachedAge then 1 else 4
abbrev bhNights (reachedAge : Bool) (healed : Nat) : Nat := if reachedAge then 4 else healed

theorem textualCase (h : Nat) :
    ((words.drop 9).take 4 = ["נותנין", "לה", "ארבעה", "לילות"]) ∧
    (bsNights false = 4 ∧ bhNights false h = h) := by
  refine ⟨by decide, ?_⟩
  simp [bsNights, bhNights]

theorem consequence (h : Nat) :
    ((words.drop 31).take 5 = ["עד", "מוצאי", "שבת", "ארבע", "לילות"]) ∧
    (bsNights true = 1 ∧ bhNights true h = 4) := by
  refine ⟨by decide, ?_⟩
  simp [bsNights, bhNights]

end Talmud.NightsGivenToAYoungBride
