import VerifiedTalmud.Catalog
/-! 39a:13. A private cistern takes its owner’s Shabbat boundary, yet flowing rivers and springs are like everyone’s feet; the model gives the owner’s boundary only to water that does not flow. The mishna speaks of collected water; for collected water in a private cistern the owner’s boundary applies. -/
namespace Talmud.PrivateCisternAndFlowingSprings
open Catalog

def words : List String := ["גמ׳", "רמי", "ליה", "רבא", "לרב", "נחמן", "תנן", "בור", "של", "יחיד", "כרגלי", "היחיד", "ורמינהו", "נהרות", "המושכין", "ומעינות", "הנובעין", "הרי", "הן", "כרגלי", "כל", "אדם", "אמר", "(רבא)", "הכא", "במאי", "עסקינן)", "במכונסין", "ואתמר", "נמי", "א\"ר", "חייא", "בר", "אבין", "אמר", "שמואל", "במכונסין:"]

abbrev boundaryOfOwner (privateCistern flowing : Bool) := privateCistern && !flowing
abbrev resolved (collectedWater cisternPrivate : Bool) := collectedWater && cisternPrivate

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["רמי", "ליה", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 2 = ["לרב", "נחמן"]) else
  if p = «rav-hiyya-b-avin» then decide ((words.drop 31).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 15 = ["בור", "של", "יחיד", "כרגלי", "היחיד", "ורמינהו", "נהרות", "המושכין", "ומעינות", "הנובעין", "הרי", "הן", "כרגלי", "כל", "אדם"]) ∧
    (boundaryOfOwner true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 6 = ["חייא", "בר", "אבין", "אמר", "שמואל", "במכונסין:"]) ∧
    (resolved true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PrivateCisternAndFlowingSprings
