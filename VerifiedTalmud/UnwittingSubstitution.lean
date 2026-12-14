import VerifiedTalmud.Catalog
/-! 17a:3–5. The verse includes the unwitting act with the deliberate one. The second version in the passage says the unwitting act consecrates in substitution but not in ordinary consecration. Ḥizkiya, who gives the case, is not linked because the name is shared. -/
namespace Talmud.UnwittingSubstitution
open Catalog

def paragraph3 : List String := ["גמ׳", "מ\"ט", "דר'", "יוסי", "בר'", "יהודה", "אמר", "קרא", "יהיה", "קודש", "לרבות", "שוגג", "כמזיד"]
def paragraph4 : List String := ["ה\"ד", "שוגג", "כמזיד", "אמר", "חזקיה", "כסבור", "שהוא", "מותר", "להמיר", "גבי", "תמורה", "לקי", "גבי", "קדשי'", "לא", "לקי"]
def paragraph5 : List String := ["לישנא", "אחרינא", "גבי", "תמורה", "קדיש", "גבי", "קדשים", "לא", "קדיש"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev takesEffect (substitution unwitting : Bool) := substitution || !unwitting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 3).take 3 = ["יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 8).take 5 = ["יהיה", "קודש", "לרבות", "שוגג", "כמזיד"]) ∧
    (takesEffect true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 18).take 4 = ["כסבור", "שהוא", "מותר", "להמיר"] ∧
     (words.drop 34).take 4 = ["גבי", "קדשים", "לא", "קדיש"]) ∧
    (takesEffect false u = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.UnwittingSubstitution
