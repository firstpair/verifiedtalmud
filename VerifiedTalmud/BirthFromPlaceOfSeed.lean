import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 40a:4–5. A true flag marks birth through the natural passage. Rav Mani bar Patish explains the Rabbis’ view from the verse. The opposing view reads the same words differently. On the Rabbis’ reading a birth through the side is not covered. -/
namespace Talmud.BirthFromPlaceOfSeed
open Catalog

def paragraph4 : List String := ["גמ׳", "א\"ר", "מני", "בר", "פטיש", "מאי", "טעמייהו", "דרבנן", "אמר", "קרא", "(ויקרא", "יב,", "ב)", "אשה", "כי", "תזריע", "וילדה", "זכר", "עד", "שתלד", "במקום", "שהיא", "מזרעת"]
def paragraph5 : List String := ["ור\"ש", "ההיא", "דאפילו", "לא", "ילדה", "אלא", "כעין", "שהזריעה", "אמו", "טמאה", "לידה"]

def words : List String := paragraph4 ++ paragraph5
abbrev rabbisImpure (naturalBirth : Bool) := naturalBirth

def inPassage (p : Person) : Bool :=
  if p = «rav-mani-b-patish» then decide ((words.drop 2).take 3 = ["מני", "בר", "פטיש"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-mani-b-patish» = true ∧
     (words.drop 18).take 5 = ["עד", "שתלד", "במקום", "שהיא", "מזרעת"]) ∧
    (rabbisImpure n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-mani-b-patish» = true ∧
     (words.drop 25).take 9 = ["דאפילו", "לא", "ילדה", "אלא", "כעין", "שהזריעה", "אמו", "טמאה", "לידה"]) ∧
    (rabbisImpure n = false ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BirthFromPlaceOfSeed
