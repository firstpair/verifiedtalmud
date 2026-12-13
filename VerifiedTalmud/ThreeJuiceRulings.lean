import VerifiedTalmud.Catalog
/-! 145a:10. For Rav, Shmuel and Rabbi Yoḥanan in order, zero denotes permission, one prohibition without liability and two liability. All three allow squeezing for the food itself, and only then. The three possible outcomes occur together only when the food was cooked and the liquid is wanted. Pickled food alone cannot separate Rav from Shmuel. -/
namespace Talmud.ThreeJuiceRulings
open Catalog

def words : List String := ["גופא", "כבשים", "שסחטן", "אמר", "רב", "לגופן", "מותר", "למימיהן", "פטור", "אבל", "אסור", "ושלקות", "בין", "לגופן", "בין", "למימיהן", "מותר", "ושמואל", "אמר", "אחד", "זה", "ואחד", "זה", "לגופן", "מותר", "למימיהן", "פטור", "אבל", "אסור", "רבי", "יוחנן", "אמר", "אחד", "כבשים", "ואחד", "שלקות", "לגופן", "מותר", "למימיהן", "חייב", "חטאת"]

def outcomes (cooked liquid : Bool) : Nat × Nat × Nat := if liquid then (if cooked then 0 else 1,1,2) else (0,0,0)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 6 = ["לגופן", "מותר", "למימיהן", "פטור", "אבל", "אסור"] ∧
     (words.drop 36).take 5 = ["לגופן", "מותר", "למימיהן", "חייב", "חטאת"]) ∧
    (outcomes c l = (0,0,0) ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

theorem consequence (c l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 6 = ["ושלקות", "בין", "לגופן", "בין", "למימיהן", "מותר"] ∧
     (words.drop 32).take 9 = ["אחד", "כבשים", "ואחד", "שלקות", "לגופן", "מותר", "למימיהן", "חייב", "חטאת"]) ∧
    (outcomes c l = (0,1,2) ↔ c = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

end Talmud.ThreeJuiceRulings
