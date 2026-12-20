import VerifiedTalmud.Catalog
/-! 26a:22. Model the ramp and lack of foundation as a failed base condition. Use separate match tests for height and inside versus outside. The conjunction fails for any single reversal. Apply Shmuel’s explanation on the next page to blood reaching the altar. For these placement errors separate the stricter condition for the meat from atonement. The mishna excludes karet in these cases. -/
namespace Talmud.BloodAtTheWrongLocation
open Catalog

def words : List String := ["מתני׳", "נתנו", "על", "גבי", "הכבש", "שלא", "כנגד", "היסוד", "נתן", "את", "הניתנין", "למטה", "למעלה", "ואת", "הניתנין", "למעלה", "למטה", "ואת", "הניתנין", "בפנים", "בחוץ", "ואת", "הניתנין", "בחוץ", "בפנים", "פסול", "ואין", "בו", "כרת:"]
def context26bp1 : List String := ["גמ׳", "אמר", "שמואל", "פסול", "בשר", "אבל", "בעלים", "נתכפרו", "מאי", "טעמא", "דאמר", "קרא", "(ויקרא", "יז,", "יא)", "ואני", "נתתיו", "לכם", "על", "המזבח", "לכפר", "כיון", "שהגיע", "דם", "למזבח", "נתכפרו", "בעלים"]


def correct (base height side : Bool) := base && height && side
def meat (altar proper : Bool) := altar && proper

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context26bp1.drop 1).take 2 = ["אמר", "שמואל"]) else
  false

theorem threeCoordinates (b h s : Bool) :
    ((words.drop 2).take 6 = ["על", "גבי", "הכבש", "שלא", "כנגד", "היסוד"] ∧
     (words.drop 10).take 3 = ["הניתנין", "למטה", "למעלה"] ∧
     (words.drop 18).take 3 = ["הניתנין", "בפנים", "בחוץ"]) ∧
    (correct b h s = false ↔ b = false ∨ h = false ∨ s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> cases s <;> decide

theorem meatVersusAtonement (a p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (context26bp1.drop 3).take 5 = ["פסול", "בשר", "אבל", "בעלים", "נתכפרו"] ∧
     (context26bp1.drop 21).take 4 = ["כיון", "שהגיע", "דם", "למזבח"] ∧
     (words.drop 25).take 4 = ["פסול", "ואין", "בו", "כרת:"]) ∧
    (meat a p ≠ a ↔ a = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

end Talmud.BloodAtTheWrongLocation
