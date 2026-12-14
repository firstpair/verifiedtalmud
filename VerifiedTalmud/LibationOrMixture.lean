import VerifiedTalmud.Catalog
/-! 52b:13–16. The flags record the damage and intention. Rabbi Yirmeya: he acquires the wine on lifting it; the capital liability arrives only at the pouring. -/
namespace Talmud.LibationOrMixture
open Catalog

def paragraph13 : List String := ["מתני׳", "המטמא", "והמדמע", "והמנסך", "בשוגג", "פטור", "במזיד", "חייב:"]
def paragraph14 : List String := ["גמ׳", "איתמר", "מנסך", "רב", "אמר", "מנסך", "ממש", "ושמואל", "אמר", "מערב"]
def paragraph15 : List String := ["מ\"ד", "מערב", "מ\"ט", "לא", "אמר", "מנסך", "אמר", "לך", "מנסך", "קם", "ליה", "בדרבה", "מיניה"]
def paragraph16 : List String := ["ואידך", "כדרבי", "ירמיה", "דא\"ר", "ירמיה", "משעת", "הגבהה", "הוא", "דקנה", "מתחייב", "בנפשו", "לא", "הוי", "עד", "שעת", "ניסוך"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev liable (damaged intentional : Bool) := damaged && intentional
abbrev paysToo (acquiredAtLifting sameMomentAsCapital : Bool) := acquiredAtLifting && !sameMomentAsCapital

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 5 = ["מנסך", "רב", "אמר", "מנסך", "ממש"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 3 = ["ושמואל", "אמר", "מערב"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 32).take 2 = ["כדרבי", "ירמיה"]) else
  false

theorem textualCase (d i : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 1).take 6 = ["המטמא", "והמדמע", "והמנסך", "בשוגג", "פטור", "במזיד"]) ∧
    (liable d i = true ↔ d = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

theorem consequence (l s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 36).take 11 = ["משעת", "הגבהה", "הוא", "דקנה", "מתחייב", "בנפשו", "לא", "הוי", "עד", "שעת", "ניסוך"]) ∧
    (paysToo l s = true ↔ l = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.LibationOrMixture
