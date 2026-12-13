import VerifiedTalmud.Catalog
/-! 17b:24. Rabbi Yirmeya challenges Rabbi Zeira with Rabbi Eliezer’s ruling about a koy. With all other conditions assumed, removing the requirement of possible clarification changes this test only in a case that cannot be resolved. If clarification is unavailable, passing this single eligibility test entails that clarification is not required. The provisional offering does not settle the animal’s status. -/
namespace Talmud.ClarifiableUncertaintyOfKoy
open Catalog

def words : List String := ["איתיביה", "רבי", "ירמיה", "לרבי", "זירא", "רבי", "אליעזר", "אומר", "כוי", "חייבין", "על", "חלבו", "אשם", "תלוי", "אמר", "ליה", "רבי", "אליעזר", "סבר", "לא", "בעינן", "לברר", "איסורו"]

def uncertaintyTest (requiresResolution resolvable : Bool) := !requiresResolution || resolvable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["לרבי", "זירא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 9 = ["רבי", "אליעזר", "אומר", "כוי", "חייבין", "על", "חלבו", "אשם", "תלוי"] ∧
     (words.drop 16).take 7 = ["רבי", "אליעזר", "סבר", "לא", "בעינן", "לברר", "איסורו"]) ∧
    (uncertaintyTest true r ≠ uncertaintyTest false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 6 = ["כוי", "חייבין", "על", "חלבו", "אשם", "תלוי"] ∧
     (words.drop 19).take 4 = ["לא", "בעינן", "לברר", "איסורו"]) ∧
    (uncertaintyTest c false = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ClarifiableUncertaintyOfKoy
