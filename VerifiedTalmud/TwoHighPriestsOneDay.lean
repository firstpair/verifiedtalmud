import VerifiedTalmud.Catalog
/-! 47a:11–12. Take the figures as stated, two serving on a single day. Assume the second report concerns a different day and count each day’s two priests separately. -/
namespace Talmud.TwoHighPriestsOneDay
open Catalog

def paragraph11 : List String := ["אמרו", "עליו", "על", "רבי", "ישמעאל", "בן", "קמחית", "פעם", "אחת", "סיפר", "דברים", "עם", "ערבי", "אחד", "בשוק", "ונתזה", "צינורא", "מפיו", "על", "בגדיו", "ונכנס", "ישבב", "אחיו", "ושמש", "תחתיו", "וראתה", "אמן", "שני", "כהנים", "גדולים", "ביום", "אחד"]
def paragraph12 : List String := ["ושוב", "אמרו", "עליו", "על", "רבי", "ישמעאל", "בן", "קמחית", "פעם", "אחת", "יצא", "וסיפר", "עם", "אדון", "אחד", "בשוק", "ונתזה", "צינורא", "מפיו", "על", "בגדיו", "ונכנס", "יוסף", "(עם)", "אחיו", "ושמש", "תחתיו", "וראתה", "אמן", "שני", "כהנים", "גדולים", "ביום", "אחד"]

def words : List String := paragraph11 ++ paragraph12


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-kimhit» then decide ((words.drop 4).take 3 = ["ישמעאל", "בן", "קמחית"]) else
  false

theorem textualCase (h d : Nat) :
    (inPassage «rabbi-yishmael-b-kimhit» = true ∧
     (words.drop 25).take 7 = ["וראתה", "אמן", "שני", "כהנים", "גדולים", "ביום", "אחד"]) ∧
    (h = 2 → d = 1 → h - d = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yishmael-b-kimhit» = true ∧
     (words.drop 32).take 8 = ["ושוב", "אמרו", "עליו", "על", "רבי", "ישמעאל", "בן", "קמחית"]) ∧
    (a = 2 → b = 2 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoHighPriestsOneDay
