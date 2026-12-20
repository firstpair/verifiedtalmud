import VerifiedTalmud.Catalog
import VerifiedTalmud.GeneralRuleAndTheVeil
/-! 24b:3, 24b:13. Apply the conjunction to keep completion necessary everywhere. At the outer altar it distinguishes this test from one admitting even unfinished work. Use Levi’s list for a completed act of removal outside the veil. Compare it with the gift-only proposal that would exclude removal. -/
namespace Talmud.TwoDifferentScopeRestrictions
open Catalog

def paragraph3 : List String := ["ועבדתם", "הדר", "ערביה", "קרא"]
def paragraph13 : List String := ["תניא", "כוותיה", "דלוי", "עבודות", "שזר", "חייב", "עליהן", "מיתה", "המרים", "את", "הדשן", "ושבע", "הזאות", "שבפנים", "ושבמצורע", "והמעלה", "על", "גבי", "המזבח", "בין", "דבר", "כשר", "בין", "דבר", "פסול"]
def context24bp1 : List String := ["ולמבית", "לפרוכת", "ועבדתם", "אל", "מבית", "לפרוכת", "הוא", "דעבודת", "מתנה", "ולא", "עבודת", "סילוק", "הא", "בחוץ", "אפילו", "עבודת", "סילוק"]
def context24bp2 : List String := ["אי", "הכי", "ועבדתם", "נמי", "אל", "מבית", "לפרוכת", "הוא", "דעבודה", "תמה", "ולא", "עבודה", "שיש", "אחריה", "עבודה", "הא", "בחוץ", "אפילו", "עבודה", "שיש", "אחריה", "עבודה"]
def context24bp12 : List String := ["תניא", "כוותיה", "דרב", "תניא", "כוותיה", "דלוי", "תניא", "כוותיה", "דרב", "עבודות", "שזר", "חייב", "עליהם", "מיתה", "זריקת", "דם", "בין", "לפנים", "בין", "לפני", "ולפנים", "והמזה", "בחטאת", "העוף", "והממצה", "והמקטיר", "בעולת", "העוף", "והמנסך", "שלשה", "לוגין", "מים", "ושלשה", "לוגין", "יין"]
def words : List String := paragraph3 ++ paragraph13

def liable (inside gift complete : Bool) :=
  GeneralRuleAndTheVeil.covered inside gift && complete

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 6).take 1 = ["דלוי"]) else
  false

theorem rejoinedByTheVerb (gift doneWork : Bool) :
    ((context24bp1.drop 12).take 5 = ["הא", "בחוץ", "אפילו", "עבודת", "סילוק"] ∧
     (context24bp2.drop 15).take 7 = ["הא", "בחוץ", "אפילו", "עבודה", "שיש", "אחריה", "עבודה"] ∧
     (words.drop 0).take 4 = ["ועבדתם", "הדר", "ערביה", "קרא"]) ∧
    (liable false gift doneWork ≠ GeneralRuleAndTheVeil.covered false gift ↔ doneWork = false) := by
  refine ⟨by decide, ?_⟩
  cases gift <;> cases doneWork <;> decide

theorem removingAshes (finished : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (context24bp12.drop 0).take 3 = ["תניא", "כוותיה", "דרב"] ∧
     (words.drop 4).take 3 = ["תניא", "כוותיה", "דלוי"] ∧
     (words.drop 12).take 3 = ["המרים", "את", "הדשן"]) ∧
    (liable false false finished ≠ (false && finished) ↔ finished = true) := by
  refine ⟨by decide, ?_⟩
  cases finished <;> decide

end Talmud.TwoDifferentScopeRestrictions
