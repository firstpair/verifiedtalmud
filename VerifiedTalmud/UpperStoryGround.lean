import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 117b:12-13. Natan assigns a third to the upper owner when neither can rebuild. Others give a quarter.
MODEL: Compare the two positive shares with exact units and assign the remaining land to the lower owner. No rounding.
-/
namespace Talmud.UpperStoryGround
open Catalog

def share (v : Option Person) (land upper : Nat) :=
  land=if v=some «rabbi-natan-habavli» then 3*upper else 4*upper

def attribution13 : List String := ["תניא", "רבי", "נתן", "אומר", "תחתון", "נוטל", "שני", "חלקים", "והעליון", "שליש", "ואחרים", "אומרים", "תחתון", "נוטל", "שלשה", "חלקים", "והעליון", "נוטל", "רביע", "אמר", "רבה", "נקוט", "דרבי", "נתן", "בידך", "דדיינא", "הוא", "ונחית", "לעומקא", "דדינא", "קא", "סבר", "כמה", "מפסיד", "עלייה", "בבית", "תילתא", "הלכך", "אית", "ליה", "תילתא:"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((attribution13.drop 20).take 1 = ["רבה"]) else
  false

theorem difference (n a b : Nat) (h : share (some «rabbi-natan-habavli») n a) (k : share none n b) :
    (participant «rabbah-b-nachmani» = true) ∧
    (12*(a-b)=n ∧ n-b-(n-a)=a-b) := by
  refine ⟨by decide, ?_⟩
  simp [share] at *; omega

theorem integral (n : Nat) :
    (participant «rabbah-b-nachmani» = true) ∧
    ((∃ a b, share (some «rabbi-natan-habavli») n a ∧ share none n b) ↔ n%12=0) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨a,b,h,k⟩; simp [share] at *; omega
  · intro h; exact ⟨n/3,n/4,by simp [share]; omega⟩

end Talmud.UpperStoryGround
