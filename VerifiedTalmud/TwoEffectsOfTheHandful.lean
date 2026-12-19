import VerifiedTalmud.Catalog
/-! 12a:8–9. Hold eating prohibited for both defective remainders under comparison. Record a possible effect for improper-time liability separately from release from misuse. In the proposed external-defect analogy an intact remainder can have effects without becoming edible. Even granting Rabbi Akiva’s efficacy for an intact item taken outside, the remainder here is itself deficient. The reply leaves it subject to misuse and does not establish the improper-time status either. -/
namespace Talmud.TwoEffectsOfTheHandful
open Catalog

def paragraph8 : List String := ["גמ׳", "איבעיא", "להו", "לדברי", "האומר", "שירים", "שחסרו", "בין", "קמיצה", "להקטרה", "מקטיר", "קומץ", "עליהן", "וקיימא", "לן", "דאותן", "שירים", "אסורים", "באכילה", "מהו", "דתיהני", "להו", "הקטרה", "למיקבעינהו", "בפיגול"]
def paragraph9 : List String := ["ולפקינהו", "מידי", "מעילה"]

def words : List String := paragraph8 ++ paragraph9
def context12ap10 : List String := ["אמר", "רב", "הונא", "אפילו", "לר\"ע", "דאמר", "זריקה", "מועלת", "ליוצא", "ה\"מ", "יוצא"]
def context12ap11 : List String := ["דאיתיה", "בעיניה", "ופסול", "מחמת", "דבר", "אחר", "הוא", "אבל", "חסרון", "דפסולא", "דגופיה", "הוא", "לא", "מהני", "ליה", "הקטרה"]
def effects (present outsideAllowed : Bool) :=
  (false, present && outsideAllowed, present && outsideAllowed)
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context12ap10.drop 0).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rabbi-akiva» then decide ((context12ap10.drop 4).take 1 = ["לר\"ע"]) else
  false

theorem textualCase (p a : Bool) :
    ((words.drop 5).take 5 = ["שירים", "שחסרו", "בין", "קמיצה", "להקטרה"] ∧
     (words.drop 17).take 2 = ["אסורים", "באכילה"] ∧
     (words.drop 23).take 2 = ["למיקבעינהו", "בפיגול"]) ∧
    ((effects p a).1 = false ∧ ((effects p a).2.1 = true ↔ p = true ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 25).take 3 = ["ולפקינהו", "מידי", "מעילה"]) ∧
    (((context12ap11.drop 8).take 8 = ["חסרון", "דפסולא", "דגופיה", "הוא", "לא", "מהני", "ליה", "הקטרה"]) ∧ (effects false a = (false, false, false) ∧ (effects true a).2.2 = a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoEffectsOfTheHandful
