import VerifiedTalmud.Catalog
/-! 96b:6–9. Measure affected and total surface in the same units and assume each relevant washing duty applies. Fix a single vessel and two nonempty subregions. -/
namespace Talmud.VesselCleaningAndLocalBloodContact
open Catalog

def paragraph6 : List String := ["א\"ל", "מי", "דמי", "דם", "לא", "מפעפע", "בישול", "מפעפע", "ועוד", "תניא", "חומר", "בהזאה", "ממריקה", "ושטיפה", "וחומר", "במריקה", "ושטיפה", "מבהזאה"]
def paragraph7 : List String := ["חומר", "בהזאה", "שהזאה", "ישנה", "בחטאות", "החיצונות", "ובחטאות", "הפנימיות", "וישנה", "לפני", "זריקה", "מה", "שאין", "כן", "במריקה", "ושטיפה"]
def paragraph8 : List String := ["חומר", "במריקה", "ושטיפה", "שהמריקה", "ושטיפה", "נוהגת", "בין", "בקדשי", "קדשים", "בין", "בקדשים", "קלים", "בישל", "במקצת", "הכלי", "טעון", "מריקה", "ושטיפה", "כל", "הכלי", "מה", "שאין", "כן", "בהזאה"]
def paragraph9 : List String := ["א\"ל", "אי", "תניא", "תניא", "וטעמא", "מאי", "אמר", "קרא", "(ויקרא", "ו,", "כא)", "ואם", "בכלי", "נחשת", "בושלה", "ואפילו", "במקצת", "כלי:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev washExtent (heated : Bool) (affected total : Nat) := if heated ∧ 0 < affected then total else affected

theorem textualCase (a n : Nat) :
    ((words.drop 3).take 5 = ["דם", "לא", "מפעפע", "בישול", "מפעפע"] ∧
     (words.drop 46).take 8 = ["בישל", "במקצת", "הכלי", "טעון", "מריקה", "ושטיפה", "כל", "הכלי"]) ∧
    (a ≤ n → (washExtent true a n > washExtent false a n ↔ 0 < a ∧ a < n)) := by
  refine ⟨by decide, ?_⟩
  simp [washExtent] <;> split <;> omega

theorem consequence (a b n : Nat) :
    ((words.drop 69).take 7 = ["ואם", "בכלי", "נחשת", "בושלה", "ואפילו", "במקצת", "כלי:"]) ∧
    (0 < a → a ≤ b → b ≤ n → washExtent true a n = washExtent true b n) := by
  refine ⟨by decide, ?_⟩
  intro ha hab _
  simp [washExtent, ha, Nat.lt_of_lt_of_le ha hab]

end Talmud.VesselCleaningAndLocalBloodContact
