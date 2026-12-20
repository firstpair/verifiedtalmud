import VerifiedTalmud.Catalog
/-! 86b:1, 86b:7. Use the two extremes from the question and the intermediate case in the answer. Only the dried but not wholly consumed limb changes treatment across midnight. The intervening mishna also mentions the ramp and vessels. Assume the limbs detached before the first midnight and were restored after it but before dawn. Mark the time deemed consumed by each view. The disagreement lasts from dawn to the next midnight. -/
namespace Talmud.HardenedLimbsAndTheNextMidnight
open Catalog

def paragraph1 : List String := ["בשרירי", "מנא", "הני", "מילי"]
def paragraph7 : List String := ["איתמר", "פירשו", "קודם", "חצות", "והחזירן", "אחר", "חצות", "רבה", "אמר"]
def context86bp2 : List String := ["אמר", "רב", "כתוב", "אחד", "אומר", "(ויקרא", "ו,", "ב)", "כל", "הלילה", "והקטיר", "וכתוב", "אחד", "אומר", "(ויקרא", "ו,", "ב)", "כל", "הלילה", "והרים"]
def context87ap1 : List String := ["חצות", "שני", "עוכלתן", "רב", "חסדא", "אמר", "עמוד", "השחר", "עוכלתן"]
def context86ap15 : List String := ["גמ׳", "ה\"ד", "אי", "דאית", "בהו", "ממש", "אפילו", "לאחר", "חצות", "נמי", "אי", "דלית", "בהו", "ממש", "אפי'", "קודם", "חצות", "נמי", "לא", "לא", "צריכא"]
def context86ap13 : List String := ["מתני׳", "וכולן", "שפקעו", "מעל", "גבי", "המזבח", "לא", "יחזיר", "וכן", "גחלת", "שפקעה", "מעל", "גבי", "המזבח", "לא", "יחזיר", "איברים", "שפקעו", "מעל", "גבי", "המזבח", "קודם", "חצות", "יחזיר", "ומועלין", "בהן", "לאחר", "חצות", "לא", "יחזיר", "ואין", "מועלין", "בהם"]
def context86ap14 : List String := ["כשם", "שהמזבח", "מקדש", "את", "הראוי", "לו", "כך", "הכבש", "מקדש", "כשם", "שהמזבח", "והכבש", "מקדשין", "את", "הראוי", "להן", "כך", "הכלים", "מקדשין:"]
def context86bp3 : List String := ["חלקיהו", "חציו", "להקטרה", "וחציו", "להרמה"]
def words : List String := paragraph1 ++ paragraph7

inductive State where
  | substantial | hardened | ash
  deriving DecidableEq
def putBack (condition : State) (beforeMidnight : Bool) :=
  match condition with
  | .substantial => true
  | .hardened => beforeMidnight
  | .ash => false

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context86bp2.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 11).take 2 = ["רבה", "אמר"]) else
  if p = «rav-chisda» then decide ((context87ap1.drop 3).take 2 = ["רב", "חסדא"]) else
  false

theorem whereTimeMatters (c : State) :
    (inPassage «rav» = true ∧
     (context86ap15.drop 2).take 4 = ["אי", "דאית", "בהו", "ממש"] ∧
     (context86ap13.drop 21).take 3 = ["קודם", "חצות", "יחזיר"] ∧
     (context86ap14.drop 0).take 3 = ["כשם", "שהמזבח", "מקדש"] ∧
     (context86bp3.drop 1).take 4 = ["חציו", "להקטרה", "וחציו", "להרמה"] ∧
     (words.drop 0).take 4 = ["בשרירי", "מנא", "הני", "מילי"]) ∧
    (putBack c true ≠ putBack c false ↔ c = .hardened) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem returnedAfterMidnight (returned dawn midnight2 t : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (context87ap1.drop 0).take 3 = ["חצות", "שני", "עוכלתן"] ∧
     (words.drop 5).take 6 = ["פירשו", "קודם", "חצות", "והחזירן", "אחר", "חצות"]) ∧
    (returned < dawn → dawn < midnight2 → ((dawn ≤ t ∧ ¬midnight2 ≤ t) ↔ returned < t ∧ dawn ≤ t ∧ t < midnight2)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HardenedLimbsAndTheNextMidnight
