import VerifiedTalmud.Catalog
/-! 16a:5–6. Both Rav and Shmuel agree that this case is disputed. Rav says all agree it is piggul, since one acts with the first intention. Shmuel says the dispute remains. -/
namespace Talmud.SilenceThenIntent
open Catalog

def paragraph5 : List String := ["גמ׳", "אמר", "רב", "מחלוקת", "שנתן", "את", "הקומץ", "בשתיקה", "ואת", "הלבונה", "במחשבה"]
def paragraph6 : List String := ["אבל", "נתן", "הקומץ", "במחשבה", "ואת", "הלבונה", "בשתיקה", "דברי", "הכל", "פיגול", "שכל", "העושה", "על", "דעת", "ראשונה", "הוא", "עושה", "ושמואל", "אמר", "עדיין", "הוא", "מחלוקת"]

def words : List String := paragraph5 ++ paragraph6
abbrev disputed (intentFirst shmuelView : Bool) := !intentFirst || shmuelView

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 28).take 1 = ["ושמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 8 = ["מחלוקת", "שנתן", "את", "הקומץ", "בשתיקה", "ואת", "הלבונה", "במחשבה"]) ∧
    (disputed false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 5 = ["ושמואל", "אמר", "עדיין", "הוא", "מחלוקת"]) ∧
    (disputed true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SilenceThenIntent
