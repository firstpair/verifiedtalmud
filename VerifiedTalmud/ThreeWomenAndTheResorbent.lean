import VerifiedTalmud.Catalog
/-! 39a:1. The flags mark a minor, a pregnant woman and a nursing woman. Any one of the three suffices. The teacher is called Rav Beivai, a name the catalog does not settle, and he is not modeled; Rav Naḥman is taken as Rav Naḥman bar Yaakov. The minor’s danger is that she conceive and die, which presupposes she can conceive. -/
namespace Talmud.ThreeWomenAndTheResorbent
open Catalog

def words : List String := ["ומי", "מעברא", "והתני", "רב", "ביבי", "קמיה", "דרב", "נחמן", "שלש", "נשים", "משמשות", "במוך", "אלו", "הן", "קטנה", "ומעוברת", "ומניקה", "קטנה", "שמא", "תתעבר", "ותמות", "מעוברת", "שמא", "תעשה", "עוברה", "סנדל", "מניקה", "שמא", "תגמול", "את", "בנה"]

abbrev mayUseResorbent (minor pregnant nursing : Bool) := minor || pregnant || nursing
abbrev dangerFromConceiving (minor conceives : Bool) := minor && conceives

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 3 = ["קמיה", "דרב", "נחמן"]) else
  false

theorem textualCase (m p n : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 9 = ["שלש", "נשים", "משמשות", "במוך", "אלו", "הן", "קטנה", "ומעוברת", "ומניקה"]) ∧
    (mayUseResorbent m p n = false ↔ m = false ∧ p = false ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> cases n <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 4 = ["קטנה", "שמא", "תתעבר", "ותמות"]) ∧
    (dangerFromConceiving true c = c ∧ dangerFromConceiving false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ThreeWomenAndTheResorbent
