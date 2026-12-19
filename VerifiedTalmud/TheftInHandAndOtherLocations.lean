import VerifiedTalmud.Catalog
/-! 65a:1–2. Limit the model to the thief’s own four listed locations. The doubled expression extends literal hand to all four. The two different forms support both extensions. Use an actual thief with the stolen item found on his roof and no oath. The location and oath extensions are independently needed for this case. -/
namespace Talmud.TheftInHandAndOtherLocations
open Catalog

def paragraph1 : List String := ["אין", "לי", "אלא", "ידו", "גגו", "חצירו", "וקרפיפו", "מנין", "ת\"ל", "(שמות", "כב,", "ג)", "אם", "המצא", "תמצא", "מ\"מ"]
def paragraph2 : List String := ["א\"כ", "לימא", "קרא", "או", "המצא", "המצא", "או", "תמצא", "תמצא", "מדשני", "קרא", "ש\"מ", "תרתי:"]

def words : List String := paragraph1 ++ paragraph2
def context64bp20 : List String := ["אלא", "שנים", "ישלם", "דכתב", "רחמנא", "בגנב", "עצמו", "למה", "לי", "דאפילו", "שלא", "בשבועה"]
def context64bp21 : List String := ["והאי", "אם", "המצא", "להכי", "הוא", "דאתא", "הא", "מיבעי", "ליה", "לכדתניא", "ידו"]
inductive Place where
  | hand | roof | courtyard | enclosure
  deriving DecidableEq
def within (expanded : Bool) (p : Place) := expanded || p == .hand
def doubleDue (expanded noOathNeeded sworn : Bool) (p : Place) :=
  within expanded p && (noOathNeeded || sworn)

theorem textualCase (p : Place) :
    ((words.drop 0).take 8 = ["אין", "לי", "אלא", "ידו", "גגו", "חצירו", "וקרפיפו", "מנין"]) ∧
    (((context64bp21.drop 9).take 2 = ["לכדתניא", "ידו"]) ∧ (within true p = true ∧ (within false p = true ↔ p = .hand))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 19).take 10 = ["או", "המצא", "המצא", "או", "תמצא", "תמצא", "מדשני", "קרא", "ש\"מ", "תרתי:"]) ∧
    (((context64bp20.drop 9).take 3 = ["דאפילו", "שלא", "בשבועה"]) ∧ (doubleDue true true false .roof = true ∧ doubleDue false true false .roof = false ∧ doubleDue true false false .roof = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheftInHandAndOtherLocations
