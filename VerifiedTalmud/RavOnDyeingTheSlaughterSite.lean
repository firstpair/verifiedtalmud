import VerifiedTalmud.Catalog
/-! 75b:1. The first flag marks liability for dyeing, the second for taking a life. Rav’s statement is emended: he is liable for dyeing as well, not instead of taking a life. The first flag marks a slaughterer who sells meat, the second that people see the blood. Rav explains that the seller wants the slaughter site covered in blood so people see it fresh and come to buy. -/
namespace Talmud.RavOnDyeingTheSlaughterSite
open Catalog

def words : List String := ["משום", "צובע", "אין", "משום", "נטילת", "נשמה", "לא", "אימא", "אף", "משום", "צובע", "אמר", "רב", "מילתא", "דאמרי", "אימא", "בה", "מילתא", "דלא", "ליתו", "דרי", "בתראי", "וליחכו", "עלי", "צובע", "במאי", "ניחא", "ליה", "ניחא", "דליתווס", "בית", "השחיטה", "דמא", "כי", "היכי", "דליחזוה", "אינשי", "וליתו", "ליזבנו", "מיניה:"]

abbrev liable (dyeing takingLife : Bool) : Bool := dyeing || takingLife
abbrev wantsDye (seller seen : Bool) : Bool := seller && seen

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 12).take 1 = ["רב"]) else
  false

theorem textualCase (t d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["אימא", "אף", "משום", "צובע"]) ∧
    (liable true t = true ∧ liable d true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 28).take 5 = ["ניחא", "דליתווס", "בית", "השחיטה", "דמא"]) ∧
    (wantsDye true s = s ∧ wantsDye false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavOnDyeingTheSlaughterSite
