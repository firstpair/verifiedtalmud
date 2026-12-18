import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 47b:3–4. Rav Adda bar Ahava challenges the timing of atonement from the absence of mourning. No ordinal is supplied. Compare burial alone with the further requirement in the reply. Use the sequence of bone collection as evidence for the proposed timing. Do not infer a new obligation of mourning. -/
namespace Talmud.BurialAndTheAdditionalCondition
open Catalog

def paragraph3 : List String := ["מותיב", "רב", "אדא", "בר", "אהבה", "לא", "היו", "מתאבלין", "אלא", "אוננין", "שאין", "אנינות", "אלא", "בלב", "ואי", "סלקא", "דעתך", "כיון", "דאיקבור", "הויא", "להו", "כפרה", "ליאבלו"]
def paragraph4 : List String := ["בעינן", "נמי", "עיכול", "בשר", "דיקא", "נמי", "דקתני", "נתעכל", "הבשר", "מלקטין", "את", "העצמות", "וקוברין", "אותן", "במקומן", "שמע", "מינה"]

def words : List String := paragraph3 ++ paragraph4
abbrev atoned (requireDecay buried decayed : Bool) := buried && (!requireDecay || decayed)

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((words.drop 1).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase (b d : Bool) :
    (inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     (words.drop 14).take 9 = ["ואי", "סלקא", "דעתך", "כיון", "דאיקבור", "הויא", "להו", "כפרה", "ליאבלו"] ∧
     (words.drop 23).take 4 = ["בעינן", "נמי", "עיכול", "בשר"]) ∧
    (atoned false b d ≠ atoned true b d ↔ b = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 30).take 8 = ["נתעכל", "הבשר", "מלקטין", "את", "העצמות", "וקוברין", "אותן", "במקומן"]) ∧
    (atoned true true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BurialAndTheAdditionalCondition
