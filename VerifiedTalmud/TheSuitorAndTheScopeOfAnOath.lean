import VerifiedTalmud.Catalog
/-! 80a:10. Record only whether a proposal falls within the scope of the reported words. A literal reading includes all who apply. The two readings diverge exactly on an unsuitable applicant. The Sages interpret her intention by suitability, as in the preceding rule about waiting for an appropriate match. Two successive unsuitable offers supply no qualifying applicant. -/
namespace Talmud.TheSuitorAndTheScopeOfAnOath
open Catalog

def words : List String := ["ומעשה", "באשה", "אחת", "שהיה", "בנה", "מיצר", "לה", "וקפצה", "ונשבעה", "כל", "מי", "שיבא", "איני", "מחזירתו", "וקפצו", "עליה", "בני", "אדם", "שאינן", "מהוגנין", "וכשבא", "הדבר", "אצל", "חכמים", "אמרו", "לא", "נתכוונה", "זו", "אלא", "להגון", "לה"]
def context80ap9 : List String := ["וכן", "מי", "שנדר", "ליקח", "בית", "וליקח", "אשה", "בארץ", "ישראל", "אין", "מחייבין", "אותו", "ליקח", "מיד", "עד", "שימצא", "את", "ההוגנת", "לו"]


def included (readForSuitability offered suitable : Bool) :=
  offered && (!readForSuitability || suitable)

theorem literalScope (offered suitable : Bool) :
    ((words.drop 9).take 5 = ["כל", "מי", "שיבא", "איני", "מחזירתו"] ∧
     (words.drop 14).take 6 = ["וקפצו", "עליה", "בני", "אדם", "שאינן", "מהוגנין"]) ∧
    (included false offered suitable ≠ included true offered suitable ↔ offered = true ∧ suitable = false) := by
  refine ⟨by decide, ?_⟩
  cases offered <;> cases suitable <;> decide

theorem intent (first second : Bool) :
    ((context80ap9.drop 9).take 10 = ["אין", "מחייבין", "אותו", "ליקח", "מיד", "עד", "שימצא", "את", "ההוגנת", "לו"] ∧
     (words.drop 24).take 7 = ["אמרו", "לא", "נתכוונה", "זו", "אלא", "להגון", "לה"]) ∧
    ((included true first false || included true second false) = false ∧ included true true true = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases second <;> decide

end Talmud.TheSuitorAndTheScopeOfAnOath
