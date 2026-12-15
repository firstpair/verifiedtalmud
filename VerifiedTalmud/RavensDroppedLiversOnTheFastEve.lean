import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 95b:16. The first flag says it is the eve of Yom Kippur, the second that the meat was watched. Rav Kahana, whom he visited, is left unnamed until the catalog splits the Rav Kahanas. The numbers count permitted and forbidden meat about; on the eve of Yom Kippur permitted meat is more common, and the majority decides. -/
namespace Talmud.RavensDroppedLiversOnTheFastEve
open Catalog

def words : List String := ["רב", "נחמן", "מנהרדעא", "איקלע", "לגבי", "רב", "כהנא", "לפום", "נהרא", "במעלי", "יומא", "דכפורי", "אתו", "עורבי", "שדו", "כבדי", "וכוליתא", "אמר", "ליה", "שקול", "ואכול", "האידנא", "דהיתרא", "שכיח", "טפי"]

abbrev mayEat (p : Person) (eveOfFast watched : Bool) : Bool := decide (p = «rav-nahman-of-nehardea») && (eveOfFast || watched)
abbrev majorityPermitted (permitted forbidden : Nat) : Bool := decide (forbidden < permitted)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-of-nehardea» then decide ((words.drop 0).take 3 = ["רב", "נחמן", "מנהרדעא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-nahman-of-nehardea» = true ∧
     (words.drop 19).take 2 = ["שקול", "ואכול"]) ∧
    (mayEat «rav-nahman-of-nehardea» a b = true ↔ (a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (p f : Nat) :
    (inPassage «rav-nahman-of-nehardea» = true ∧
     (words.drop 21).take 4 = ["האידנא", "דהיתרא", "שכיח", "טפי"]) ∧
    (majorityPermitted p f = true ↔ f < p) := by
  refine ⟨by decide, ?_⟩
  simp [majorityPermitted]

end Talmud.RavensDroppedLiversOnTheFastEve
