import VerifiedTalmud.Catalog
import VerifiedTalmud.CountingTheParticipantsInCarrying
/-! 3a:4. Use the aligned explanation that the person who lifted can still complete the transfer. Model the complementary participants separately. Exactly one is countable when duties differ, consistent with the rule reported by Rabbi and Rabbi Ḥiyya bar Gamda. Use Rav Mattana’s twelve as the intermediate count. Keep one eligible act per divided transfer and each complete act. -/
namespace Talmud.WhichExemptActsCanBeCompleted
open Catalog

def words : List String := ["מ\"מ", "תרתי", "סרי", "הויין", "פטורי", "דאתי", "בהו", "לידי", "חיוב", "חטאת", "קא", "חשיב", "דלא", "אתי", "בהו", "לידי", "חיוב", "חטאת", "לא", "קא", "חשיב"]
def context3ap5 : List String := ["שניהן", "פטורין", "והא", "אתעבידא", "מלאכה", "מבינייהו", "תניא", "ר'", "אומר", "(ויקרא", "ד,", "כז)", "מעם", "הארץ", "בעשותה", "העושה", "את", "כולה", "ולא", "העושה", "את", "מקצתה", "יחיד", "ועשה", "אותה", "חייב", "שנים", "ועשו", "אותה", "פטורין", "איתמר", "נמי", "א\"ר", "חייא", "בר", "גמדא", "נזרקה", "מפי", "חבורה", "ואמרו", "בעשותה", "יחיד", "שעשאה", "חייב", "שנים", "שעשאוה", "פטורין:"]


open CountingTheParticipantsInCarrying
def countable (raised placed : Bool) := raised && !placed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hiyya-b-gamda» then decide ((context3ap5.drop 32).take 4 = ["א\"ר", "חייא", "בר", "גמדא"]) else
  if p = «rabi» then decide ((context3ap5.drop 6).take 3 = ["תניא", "ר'", "אומר"]) else
  false

theorem splitAndIncomplete (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-hiyya-b-gamda» = true ∧
     (context3ap5.drop 41).take 6 = ["יחיד", "שעשאה", "חייב", "שנים", "שעשאוה", "פטורין:"] ∧
     (words.drop 4).take 8 = ["פטורי", "דאתי", "בהו", "לידי", "חיוב", "חטאת", "קא", "חשיב"]) ∧
    ((countable a b || countable (!a) (!b)) = (a != b) ∧ (countable a b && countable (!a) (!b)) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem twelveToEight (a b : Nat) :
    ((words.drop 0).take 4 = ["מ\"מ", "תרתי", "סרי", "הויין"] ∧
     (words.drop 12).take 9 = ["דלא", "אתי", "בהו", "לידי", "חיוב", "חטאת", "לא", "קא", "חשיב"]) ∧
    (participants a b - b = a+b ∧ participants 4 4 - 4 = 8) := by
  refine ⟨by decide, ?_⟩
  unfold participants
  omega

end Talmud.WhichExemptActsCanBeCompleted
