import VerifiedTalmud.Catalog
/-! 145a:12. For use on Shabbat, Rav distinguishes cooked from pickled vegetables only when the liquid is wanted. On Rav’s reading, the sole prohibited case in this comparison is squeezing the pickled vegetables for their liquid. He exempts it from liability. -/
namespace Talmud.RavOnSqueezingCookedVegetables
open Catalog

def words : List String := ["רב", "מתרץ", "לטעמיה", "סוחטין", "כבשים", "בשבת", "לצורך", "השבת", "אבל", "לא", "למוצ\"ש", "בד\"א", "לגופן", "אבל", "למימיהן", "פטור", "אבל", "אסור", "ושלקות", "בין", "לגופן", "בין", "למימיהן", "מותר", "וזיתים", "וענבים", "לא", "יסחוט", "ואם", "סחטן", "חייב", "חטאת"]

def vegetableRule (cooked liquid : Bool) := cooked || !liquid

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["רב"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 11).take 13 = ["בד\"א", "לגופן", "אבל", "למימיהן", "פטור", "אבל", "אסור", "ושלקות", "בין", "לגופן", "בין", "למימיהן", "מותר"]) ∧
    (vegetableRule true l ≠ vegetableRule false l ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c l : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 13).take 11 = ["אבל", "למימיהן", "פטור", "אבל", "אסור", "ושלקות", "בין", "לגופן", "בין", "למימיהן", "מותר"]) ∧
    (vegetableRule c l = false ↔ c = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

end Talmud.RavOnSqueezingCookedVegetables
