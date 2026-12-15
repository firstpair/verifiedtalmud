import VerifiedTalmud.Catalog
/-! 58b:8–9. Assume ability to pass. Rav Huna’s concern covers purchased animals and orphans. The third flag records capacity to pass in the baraita’s example. Actual posture does not enter this eligibility test. -/
namespace Talmud.RavHunasTwoExclusionsFromTithing
open Catalog

def paragraph8 : List String := ["ולשדי", "להו", "ירקא", "וליפקו", "לותיה", "אמר", "רב", "הונא", "גזירה", "משום", "לקוח", "ומשום", "יתום"]
def paragraph9 : List String := ["ת\"ר", "(ויקרא", "כז,", "לב)", "כל", "אשר", "יעבור", "תחת", "פרט", "לטריפה", "שאינה", "עוברת", "תחת", "השבט", "מצוה", "למנותן", "בשבט", "לא", "מנאן", "בשבט", "או", "שמנאן", "רבוצים", "או", "עומדים", "מנין", "תלמוד", "לומר", "(ויקרא", "כז,", "לב)", "העשירי", "קדש", "מ\"מ"]

def words : List String := paragraph8 ++ paragraph9
abbrev candidate (bought orphan passes : Bool) := !bought && !orphan && passes

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 6).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (b o : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 13 = ["ולשדי", "להו", "ירקא", "וליפקו", "לותיה", "אמר", "רב", "הונא", "גזירה", "משום", "לקוח", "ומשום", "יתום"]) ∧
    (candidate b o true = false ↔ b = true ∨ o = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 17).take 8 = ["כל", "אשר", "יעבור", "תחת", "פרט", "לטריפה", "שאינה", "עוברת"] ∧
     (words.drop 30).take 8 = ["לא", "מנאן", "בשבט", "או", "שמנאן", "רבוצים", "או", "עומדים"]) ∧
    (candidate false false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavHunasTwoExclusionsFromTithing
