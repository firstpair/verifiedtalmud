import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PressConcession
open Catalog

/- SOURCE: Pesachim 21a:2–5.
MODELING: For one se’ah above a press use Yose ben Hanina’s distinction up to the stated hundred-unit case. Separate the ability to rescue a quarter-log from the threshold. Follow Rava’s reversal of who concedes. -/

def passive (p : Person) (ordinary : Nat) (rescue : Prop) :=
 p=«rabbi-yose-b-chanina» ∧ ordinary=100 ∧ ¬rescue

def attribution4 : List String := ["תניא", "נמי", "הכי", "חבית", "שנשברה", "בגת", "העליונה", "ותחתיה", "מאה", "חולין", "טמאין", "מודה", "רבי", "אליעזר", "לרבי", "יהושע", "שאם", "יכול", "להציל", "ממנה", "רביעית", "בטהרה", "יציל", "ואם", "לאו", "תרד", "ותטמא", "ואל", "יטמאנה", "ביד"]
def attribution5 : List String := ["האי", "מודה", "רבי", "אליעזר", "לרבי", "יהושע", "מודה", "רבי", "יהושע", "לר'", "אליעזר", "מיבעי", "ליה", "אמר", "רבא", "איפוך"]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution4.drop 12).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution4.drop 14).take 2 = ["לרבי", "יהושע"]) else
  if p = «rava» then decide ((attribution5.drop 13).take 2 = ["אמר", "רבא"]) else
  false

theorem edge (a : Nat) (r : Prop) : (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rava» = true) ∧
    (passive «rabbi-yose-b-chanina» (a+1) r ↔ a=99 ∧ ¬r) := by
  refine ⟨by decide, ?_⟩
  unfold passive at *
  grind

theorem failure (a : Nat) (r : Prop) (k : a≤100) : (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rava» = true) ∧
    (¬passive «rabbi-yose-b-chanina» a r ↔ a<100 ∨ r) := by
  refine ⟨by decide, ?_⟩
  unfold passive at *
  grind

end Talmud.PressConcession
