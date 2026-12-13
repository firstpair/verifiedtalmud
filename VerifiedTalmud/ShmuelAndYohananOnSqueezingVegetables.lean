import VerifiedTalmud.Catalog
/-! 145a:13–14. Restrict the comparison to pickled or cooked vegetables for use on Shabbat. The two readings agree on prohibition for the liquid but differ on liability precisely there. A function observing only permission cannot reconstruct liability across both reports. The common prohibition has both an exempt and a liable case. -/
namespace Talmud.ShmuelAndYohananOnSqueezingVegetables
open Catalog

def paragraph13 : List String := ["שמואל", "מתרץ", "לטעמיה", "סוחטין", "כבשים", "בשבת", "לצורך", "השבת", "הוא", "הדין", "לשלקות", "בד\"א", "לגופן", "אבל", "למימיהן", "פטור", "אבל", "אסור", "וזיתים", "וענבים", "לא", "יסחוט", "ואם", "סחט", "חייב", "חטאת"]
def paragraph14 : List String := ["ר'", "יוחנן", "מתרץ", "לטעמיה", "סוחטין", "כבשים", "לצורך", "השבת", "אבל", "לא", "למוצ\"ש", "אחד", "כבשים", "ואחד", "שלקות", "בד\"א", "לגופן", "אבל", "למימיהן", "לא", "יסחוט", "ואם", "סחט", "נעשה", "כמי", "שסחט", "זיתים", "וענבים", "וחייב", "חטאת"]

def words : List String := paragraph13 ++ paragraph14
def liable (yohanan liquid : Bool) := yohanan && liquid
def permitted (liquid : Bool) := !liquid

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 1 = ["יוחנן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 6 = ["לגופן", "אבל", "למימיהן", "פטור", "אבל", "אסור"] ∧
     (words.drop 42).take 5 = ["לגופן", "אבל", "למימיהן", "לא", "יסחוט"] ∧
     (words.drop 54).take 2 = ["וחייב", "חטאת"]) ∧
    ((liable true l ≠ liable false l) ↔ permitted l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 3 = ["פטור", "אבל", "אסור"] ∧
     (words.drop 49).take 7 = ["נעשה", "כמי", "שסחט", "זיתים", "וענבים", "וחייב", "חטאת"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ y l, f (permitted l) = liable y l) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h true true).symm.trans (h false true); contradiction

end Talmud.ShmuelAndYohananOnSqueezingVegetables
