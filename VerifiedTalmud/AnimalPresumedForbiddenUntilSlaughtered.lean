import VerifiedTalmud.Catalog
/-! 25a:13–14. The first flag marks proper slaughter; without it the animal stays forbidden. Permitted unless it becomes known how it became tereifa; the second flag marks that knowledge. -/
namespace Talmud.AnimalPresumedForbiddenUntilSlaughtered
open Catalog

def paragraph13 : List String := ["(לאפוקי)", "מאי", "קמ\"ל", "אילימא", "לאפוקי", "מדרב", "הונא", "דאמר", "רב", "הונא", "בהמה", "בחייה", "בחזקת", "איסור", "עומדת", "עד", "שיודע", "לך", "במה", "נשחטה"]
def paragraph14 : List String := ["נשחטה", "בחזקת", "היתר", "עומדת", "עד", "שיודע", "לך", "במה", "נטרפה"]

def words : List String := paragraph13 ++ paragraph14
abbrev permittedMeat (properlySlaughtered knownTereifa : Bool) := properlySlaughtered && !knownTereifa

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 7).take 3 = ["דאמר", "רב", "הונא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 10).take 5 = ["בהמה", "בחייה", "בחזקת", "איסור", "עומדת"]) ∧
    (permittedMeat false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 20).take 9 = ["נשחטה", "בחזקת", "היתר", "עומדת", "עד", "שיודע", "לך", "במה", "נטרפה"]) ∧
    (permittedMeat true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AnimalPresumedForbiddenUntilSlaughtered
