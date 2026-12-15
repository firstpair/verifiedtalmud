import VerifiedTalmud.Catalog
/-! 53b:11–13. Each party may be unwitting, intentional or coerced, three states, so nine combinations; the mishna lists mixed ones and Rabbi Ḥiyya adds the three where both are alike. Either way the levir acquires her. The first flag marks a man asleep, the second coercion by gentiles. Rava holds there is no coercion for forbidden relations, since arousal requires intent, so the Gemara turns to one who is asleep, as Rav Yehuda says. -/
namespace Talmud.LevirAsleepNotCoerced
open Catalog

def paragraph11 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "הוא", "שוגג", "והיא", "קמכוונה", "למצוה", "אי", "נמי", "הוא", "מזיד", "והיא", "קמכוונה", "למצוה", "אלא", "אפי'", "הוא", "שוגג", "והיא", "מזידה", "דתרוייהו", "לא", "קמכווני", "לשם", "מצוה", "אפילו", "הכי", "קנה", "תני", "ר'", "חייא", "אפי'", "שניהם", "שוגגים", "שניהם", "מזידים", "שניהם", "אנוסים"]
def paragraph12 : List String := ["אנוס", "דמתניתין", "היכי", "דמי", "אילימא", "כשאנסוהו", "עובדי", "כוכבים", "ובא", "עליה", "והאמר", "רבא", "אין", "אונס", "לערוה", "לפי", "שאין", "קישוי", "אלא", "לדעת"]
def paragraph13 : List String := ["אלא", "בישן", "והאמר", "רב", "יהודה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev pairsOf (states : Nat) : Nat := states * states
abbrev coercionCounts (asleep byGentiles : Bool) : Bool := asleep

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 31).take 3 = ["תני", "ר'", "חייא"]) else
  if p = «rava» then decide ((words.drop 51).take 2 = ["והאמר", "רבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 64).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 37).take 4 = ["שניהם", "מזידים", "שניהם", "אנוסים"]) ∧
    (pairsOf 3 = 9 ∧ pairsOf 3 - 3 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 53).take 8 = ["אין", "אונס", "לערוה", "לפי", "שאין", "קישוי", "אלא", "לדעת"]) ∧
    (coercionCounts false g = false ∧ coercionCounts true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.LevirAsleepNotCoerced
