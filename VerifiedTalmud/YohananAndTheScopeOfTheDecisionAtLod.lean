import VerifiedTalmud.Catalog
/-! 74a:12–14. Treat the proposed private-case distinction as a modification of the first exception only. Across all combinations it changes the outcome only when that exception is the sole applicable one and the act is private. This compares textual positions. On the modeled reading the public branch agrees with the council in all categories. Both public and private branches agree precisely when the first category is absent or another exception also applies. -/
namespace Talmud.YohananAndTheScopeOfTheDecisionAtLod
open Catalog

def paragraph12 : List String := ["א\"ר", "יוחנן", "משום", "ר\"ש", "בן", "יהוצדק", "נימנו", "וגמרו", "בעליית", "בית", "נתזה", "בלוד", "כל", "עבירות", "שבתורה", "אם", "אומרין", "לאדם", "עבור", "ואל", "תהרג", "יעבור", "ואל", "יהרג", "חוץ", "מעבודת", "כוכבים", "וגילוי", "עריות", "ושפיכות", "דמים"]
def paragraph13 : List String := ["ועבודת", "כוכבים", "לא", "והא", "תניא", "א\"ר", "ישמעאל", "מנין", "שאם", "אמרו", "לו", "לאדם", "עבוד", "עבודת", "כוכבים", "ואל", "תהרג", "מנין", "שיעבוד", "ואל", "יהרג", "ת\"ל", "(ויקרא", "יח,", "ה)", "וחי", "בהם", "ולא", "שימות", "בהם"]
def paragraph14 : List String := ["יכול", "אפילו", "בפרהסיא", "תלמוד", "לומר", "(ויקרא", "כב,", "לב)", "ולא", "תחללו", "את", "שם", "קדשי", "ונקדשתי"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
def council (idolatry relations bloodshed : Bool) := !(idolatry || relations || bloodshed)
def exceptionTest (publicAct idolatry relations bloodshed : Bool) := council (idolatry && publicAct) relations bloodshed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 3).take 3 = ["ר\"ש", "בן", "יהוצדק"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 37).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (i r b p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 24).take 7 = ["חוץ", "מעבודת", "כוכבים", "וגילוי", "עריות", "ושפיכות", "דמים"] ∧
     (words.drop 56).take 5 = ["וחי", "בהם", "ולא", "שימות", "בהם"] ∧
     (words.drop 61).take 3 = ["יכול", "אפילו", "בפרהסיא"]) ∧
    (council i r b ≠ exceptionTest p i r b ↔ i = true ∧ r = false ∧ b = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> cases b <;> cases p <;> decide

theorem consequence (i r b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 61).take 3 = ["יכול", "אפילו", "בפרהסיא"] ∧
     (words.drop 69).take 5 = ["ולא", "תחללו", "את", "שם", "קדשי"] ∧
     (words.drop 6).take 6 = ["נימנו", "וגמרו", "בעליית", "בית", "נתזה", "בלוד"]) ∧
    ((exceptionTest true i r b = council i r b) ∧ (exceptionTest true i r b = exceptionTest false i r b ↔ i = false ∨ r = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> cases b <;> decide

end Talmud.YohananAndTheScopeOfTheDecisionAtLod
