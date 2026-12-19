import VerifiedTalmud.Catalog
/-! 9a:5. In the stated setting Rava supplies a clear refusal to eat. With that premise fixed, recognition of the oath no longer hinges on the explicit noun. Compare the reading of this formula as an intimation with a test for the noun alone. The difference occurs at a clear refusal without the noun. -/
namespace Talmud.AnOathWithoutTheNoun
open Catalog

def words : List String := ["אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "הא", "לא", "מפיק", "שבועה", "מפומיה", "קא", "משמע", "לן", "הדין"]

def context9ap4 : List String := ["(עלי", "בקרבן)", "הימנו", "בשבועה", "דלמא", "הימנו", "דאכילנא", "קאמר", "אמר", "רבא", "דאמר", "הימנו", "שלא", "אוכל"]
def understood (expressOath clearRefusal : Bool) := expressOath || clearRefusal
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context9ap4.drop 8).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (noun : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["אי", "הכי", "מאי", "למימרא"]) ∧
    (((context9ap4.drop 11).take 3 = ["הימנו", "שלא", "אוכל"]) ∧ (understood noun true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases noun <;> decide

theorem consequence (n r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 9 = ["הא", "לא", "מפיק", "שבועה", "מפומיה", "קא", "משמע", "לן", "הדין"]) ∧
    (((context9ap4.drop 11).take 3 = ["הימנו", "שלא", "אוכל"]) ∧ (understood n r ≠ n ↔ n = false ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> cases r <;> decide

end Talmud.AnOathWithoutTheNoun
