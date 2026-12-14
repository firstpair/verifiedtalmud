import VerifiedTalmud.Catalog
/-! 65a:3–4. The number counts acts of intercourse while she was a minor. Rav Ḥinnana bar Shelamya is taken to be the sage catalogued as Rav Ḥananya bar Shelemya. All acts while a minor count as one; three remain. -/
namespace Talmud.FourNightsForTheYoungBride
open Catalog

def paragraph3 : List String := ["אלא", "דיהיב", "לה", "שתים", "בימי", "קטנות", "ושתים", "בימי", "נערות", "הא", "בעא", "מיניה", "רב", "חיננא", "בר", "שלמיא", "מרב", "הגיע", "זמנה", "לראות", "תחת", "בעלה", "מהו"]
def paragraph4 : List String := ["אמר", "ליה", "כל", "בעילות", "שאתה", "בועל", "אינן", "אלא", "אחת", "והשאר", "משלימין", "לד'", "לילות"]

def words : List String := paragraph3 ++ paragraph4
abbrev nightsOwed (actsWhileMinor : Nat) : Nat := 4 - min actsWhileMinor 1

def inPassage (p : Person) : Bool :=
  if p = «rav-chananiyah-b-shelemya» then decide ((words.drop 13).take 1 = ["חיננא"]) else
  if p = «rav» then decide ((words.drop 16).take 1 = ["מרב"]) else
  false

theorem textualCase  :
    (inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 6 = ["הגיע", "זמנה", "לראות", "תחת", "בעלה", "מהו"]) ∧
    (nightsOwed 0 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Nat) :
    (inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 7 = ["כל", "בעילות", "שאתה", "בועל", "אינן", "אלא", "אחת"]) ∧
    (nightsOwed (k + 1) = 3) := by
  refine ⟨by decide, ?_⟩
  unfold nightsOwed
  omega

end Talmud.FourNightsForTheYoungBride
