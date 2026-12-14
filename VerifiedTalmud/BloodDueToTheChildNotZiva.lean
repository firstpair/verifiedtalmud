import VerifiedTalmud.Catalog
/-! 38b:17–18. “Her blood” means blood due to herself, not due to the child, both for ziva and for purification after birth. The flags mark blood due to herself and due to the child. ר״א is Rabbi Eliezer, as the English reads. The verse “she shall observe” sets one rule for all the days, so labor blood is treated alike in both. The flags mark days of niddah and of ziva. -/
namespace Talmud.BloodDueToTheChildNotZiva
open Catalog

def paragraph17 : List String := ["אמר", "רבא", "בהא", "זכינהו", "ר\"א", "לרבנן", "לאו", "אמריתו", "דמה", "דמה", "מחמת", "עצמה", "ולא", "מחמת", "ולד", "ה\"נ", "(ויקרא", "יב,", "ז)", "וטהרה", "ממקור", "דמיה", "דמיה", "מחמת", "עצמה", "ולא", "מחמת", "ולד"]
def paragraph18 : List String := ["אימא", "בימי", "נדה", "נדה", "בימי", "זיבה", "טהורה", "אמר", "קרא", "תשב", "ישיבה", "אחת", "לכולן"]

def words : List String := paragraph17 ++ paragraph18
abbrev countsAsZiva (dueToSelf dueToChild : Bool) := dueToSelf && !dueToChild
abbrev impureLabor (niddahDays zivaDays : Bool) := niddahDays || zivaDays

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 3 = ["זכינהו", "ר\"א", "לרבנן"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 22).take 6 = ["דמיה", "מחמת", "עצמה", "ולא", "מחמת", "ולד"]) ∧
    (countsAsZiva s c = true ↔ s = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (n z : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 37).take 4 = ["תשב", "ישיבה", "אחת", "לכולן"]) ∧
    (impureLabor n z = false ↔ n = false ∧ z = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases z <;> decide

end Talmud.BloodDueToTheChildNotZiva
