import VerifiedTalmud.Catalog
/-! 118a:12–13. The first flag marks straw belonging to the employer, the second Rabba’s objection. Rav Naḥman: the court does not heed an employer who pays in his own straw, but does heed him when the straw is another’s. Rabba (bar Naḥmani, addressing Rav Naḥman) holds that even with another’s property the wage is the employer’s responsibility, so the court never heeds him. -/
namespace Talmud.WorkerPaidInHisOwnStraw
open Catalog

def paragraph12 : List String := ["אין", "שומעין", "לו:", "והתניא", "שומעין", "לו", "אמר", "רב", "נחמן", "לא", "קשיא", "כאן", "בשלו", "כאן", "בשל", "חבירו"]
def paragraph13 : List String := ["א\"ל", "רבה", "לרב", "נחמן", "בשלו", "מ\"ט", "דא\"ל", "אגרא", "עלך", "בשל", "חבירו", "נמי", "שכרו", "עליו", "דתניא", "השוכר", "את", "הפועל", "לעשות", "בשלו", "והראהו", "בשל", "חבירו", "נותן", "לו", "שכרו", "משלם", "וחוזר", "ונוטל", "מבעל", "הבית", "מה", "שההנה", "אותו"]

def words : List String := paragraph12 ++ paragraph13
abbrev heedEmployer (ownStraw rabbaView : Bool) : Bool := !ownStraw && !rabbaView

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 18).take 2 = ["לרב", "נחמן"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 17).take 1 = ["רבה"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 11).take 5 = ["כאן", "בשלו", "כאן", "בשל", "חבירו"]) ∧
    (heedEmployer true false = false ∧ heedEmployer false false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 25).take 5 = ["בשל", "חבירו", "נמי", "שכרו", "עליו"]) ∧
    (heedEmployer o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WorkerPaidInHisOwnStraw
