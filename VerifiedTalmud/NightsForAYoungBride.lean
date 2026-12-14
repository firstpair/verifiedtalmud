import VerifiedTalmud.Catalog
/-! 6a:7–8. Beit Shammai give her four nights. A Wednesday wedding, the fourth day, runs to the seventh: four nights. Beit Hillel give her until Saturday night, four nights, where Beit Shammai give only the first night. Rav Ḥisda raises this mishna as an objection. -/
namespace Talmud.NightsForAYoungBride
open Catalog

def paragraph7 : List String := ["מתיב", "רב", "חסדא", "תינוקת", "שלא", "הגיע", "זמנה", "לראות", "ונשאת", "ב\"ש", "אומרים", "נותנין", "לה", "ארבעה", "לילות", "וב\"ה", "אומרים", "עד", "שתחיה", "המכה"]
def paragraph8 : List String := ["הגיע", "זמנה", "לראות", "ונשאת", "בש\"א", "נותנין", "לה", "לילה", "הראשון", "ובית", "הלל", "אומרים", "עד", "מוצאי", "שבת", "ארבעה", "לילות"]

def words : List String := paragraph7 ++ paragraph8
abbrev nightsUntil (weddingDay lastDay : Nat) : Nat := lastDay - weddingDay + 1

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "חסדא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 11).take 4 = ["נותנין", "לה", "ארבעה", "לילות"]) ∧
    (nightsUntil 4 7 = 4 ∧ nightsUntil d d = 1) := by
  refine ⟨by decide, ?_⟩
  unfold nightsUntil
  omega

theorem consequence (d n : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 32).take 5 = ["עד", "מוצאי", "שבת", "ארבעה", "לילות"]) ∧
    (nightsUntil 4 7 = 4 ∧ nightsUntil 4 4 = 1 ∧ nightsUntil d (d + n) = n + 1) := by
  refine ⟨by decide, ?_⟩
  unfold nightsUntil
  omega

end Talmud.NightsForAYoungBride
