import VerifiedTalmud.Catalog
/-! 110b:17. The principal receives the work but did not hire directly. The agent hired but designated the principal as payer. Test this specific prohibition independently of the underlying duty to pay. The continuation challenges the exemption where the agent assumes personal payment. In the hiring agent’s case that change supplies the missing ground for responsibility even when another receives the work. -/
namespace Talmud.HiringByAnIntermediary
open Catalog

def words : List String := ["ת\"ר", "האומר", "לחבירו", "צא", "שכור", "לי", "פועלים", "שניהן", "אין", "עוברין", "משום", "בל", "תלין", "זה", "לפי", "שלא", "שכרן"]
def context111ap1 : List String := ["וזה", "לפי", "שאין", "פעולתו", "אצלו", "היכי", "דמי", "אי", "דאמר", "להו", "שכרכם", "עלי", "שכרו", "עליו", "הוא", "דתניא", "השוכר", "את", "הפועל", "לעשות", "בשלו", "והראהו", "בשל", "חבירו", "נותן", "לו", "שכרו", "משלם", "וחוזר", "ונוטל", "מבעל", "הבית", "מה", "שההנה", "אותו"]
def context111ap2 : List String := ["לא", "צריכא", "דאמר", "להו", "שכרכם", "על", "בעל", "הבית"]


def exposed (hired workForHim undertook : Bool) := hired && (workForHim || undertook)

theorem twoParties :
    ((context111ap1.drop 0).take 5 = ["וזה", "לפי", "שאין", "פעולתו", "אצלו"] ∧
     (context111ap2.drop 4).take 4 = ["שכרכם", "על", "בעל", "הבית"] ∧
     (words.drop 3).take 10 = ["צא", "שכור", "לי", "פועלים", "שניהן", "אין", "עוברין", "משום", "בל", "תלין"]) ∧
    (exposed false true false = false ∧ exposed true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem promise (work : Bool) :
    ((context111ap1.drop 0).take 5 = ["וזה", "לפי", "שאין", "פעולתו", "אצלו"] ∧
     (context111ap1.drop 10).take 5 = ["שכרכם", "עלי", "שכרו", "עליו", "הוא"] ∧
     (words.drop 13).take 4 = ["זה", "לפי", "שלא", "שכרן"]) ∧
    (exposed true work true ≠ exposed true work false ↔ work = false) := by
  refine ⟨by decide, ?_⟩
  cases work <;> decide

end Talmud.HiringByAnIntermediary
