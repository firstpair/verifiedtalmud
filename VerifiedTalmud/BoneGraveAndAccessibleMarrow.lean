import VerifiedTalmud.Catalog
/-! 126b:3–6. Add the ladle of dust from 126b:2 to the barley-sized bone and the grave structure. Each omitted route occurs once, leaving the two remaining sources for it. In the separate carcass discussion compare a sealed bone with a perforation giving access. Hold the requisite amount and kind of marrow fixed if present. -/
namespace Talmud.BoneGraveAndAccessibleMarrow
open Catalog

def paragraph3 : List String := ["עצם", "כשעורה", "מטמא", "במשא", "ובמגע", "ואינו", "מטמא", "באהל", "והיכן", "אהלו", "עם", "אחת", "מהן"]
def paragraph4 : List String := ["גולל", "ודופק", "מטמא", "במגע", "ובאהל", "ואינו", "מטמא", "במשא", "והיכן", "משאו", "עם", "אחד", "מהן:"]
def paragraph5 : List String := ["קולית", "נבלה", "וקולית", "השרץ", "וכו':", "ת\"ר", "(ויקרא", "יא,", "לט)", "בנבלתה", "ולא", "בקולית", "סתומה"]
def paragraph6 : List String := ["יכול", "אפילו", "ניקבה", "ת\"ל", "הנוגע", "יטמא", "את", "שאפשר", "ליגע", "טמא", "ואת", "שאי", "אפשר", "ליגע", "טהור"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
def context126bp2 : List String := ["מלא", "תרווד", "רקב", "מטמא", "במשא", "ובאהל", "ואינו", "מטמא", "במגע", "והיכן", "מגעו", "עם", "אחת", "מהן"]
inductive Source where
  | dust | bone | grave
  deriving DecidableEq
inductive Route where
  | contact | carrying | tent
  deriving DecidableEq
def missing : Source → Route
  | .dust => .contact
  | .bone => .tent
  | .grave => .carrying
def guardContact (containsMarrow openToTouch : Bool) := containsMarrow && openToTouch

theorem textualCase (a b : Source) (r : Route) :
    ((words.drop 0).take 8 = ["עצם", "כשעורה", "מטמא", "במשא", "ובמגע", "ואינו", "מטמא", "באהל"] ∧
     (words.drop 13).take 8 = ["גולל", "ודופק", "מטמא", "במגע", "ובאהל", "ואינו", "מטמא", "במשא"]) ∧
    (((context126bp2.drop 0).take 9 = ["מלא", "תרווד", "רקב", "מטמא", "במשא", "ובאהל", "ואינו", "מטמא", "במגע"]) ∧ ((missing a = missing b ↔ a = b) ∧ (missing .dust = r ∨ missing .bone = r ∨ missing .grave = r))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases r <;> decide

theorem consequence (marrow : Bool) :
    ((words.drop 26).take 4 = ["קולית", "נבלה", "וקולית", "השרץ"] ∧
     (words.drop 36).take 3 = ["ולא", "בקולית", "סתומה"] ∧
     (words.drop 39).take 3 = ["יכול", "אפילו", "ניקבה"] ∧
     (words.drop 45).take 9 = ["את", "שאפשר", "ליגע", "טמא", "ואת", "שאי", "אפשר", "ליגע", "טהור"]) ∧
    (guardContact marrow true ≠ guardContact marrow false ↔ marrow = true) := by
  refine ⟨by decide, ?_⟩
  cases marrow <;> decide

end Talmud.BoneGraveAndAccessibleMarrow
