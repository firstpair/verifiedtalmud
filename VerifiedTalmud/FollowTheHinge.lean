import VerifiedTalmud.Catalog
/-! 33a:3–4. The first flag marks an opening between two rooms; the second marks a side decided by the hinge socket. Rav Yehuda transmits the rule; Rav Adda, who explains the socket, is not linked. The first flag marks doors already hung; the second marks a house where the hinge rule decides. Rav Naḥman is taken as Rav Naḥman bar Yaakov, who served the Exilarch. -/
namespace Talmud.FollowTheHinge
open Catalog

def paragraph3 : List String := ["ואמר", "רב", "יהודה", "אמר", "שמואל", "במזוזה", "הלך", "אחר", "היכר", "ציר", "מאי", "היכר", "ציר", "אמר", "רב", "אדא", "אבקתא", "היכי", "דמי", "כגון", "פיתחא", "דבין", "תרי", "בתי", "בין", "בי", "גברי", "לבי", "נשי"]
def paragraph4 : List String := ["ריש", "גלותא", "בנא", "ביתא", "אמר", "ליה", "לרב", "נחמן", "קבע", "לי", "מזוזתא", "א\"ר", "נחמן", "תלי", "דשי", "ברישא"]

def words : List String := paragraph3 ++ paragraph4
abbrev decidesBy (twoRooms hinge : Bool) : Bool := !twoRooms || hinge
abbrev canFix (doorsHung hingeRule : Bool) : Bool := !hingeRule || doorsHung

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 36).take 1 = ["נחמן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 5 = ["במזוזה", "הלך", "אחר", "היכר", "ציר"] ∧
     (words.drop 19).take 5 = ["כגון", "פיתחא", "דבין", "תרי", "בתי"]) ∧
    (decidesBy true h = h ∧ decidesBy false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 42).take 3 = ["תלי", "דשי", "ברישא"]) ∧
    (canFix d true = d ∧ canFix d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FollowTheHinge
