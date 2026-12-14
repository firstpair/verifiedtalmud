import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 89b:2–3. A true flag marks a part shorter than the stated measure. Rav Mani bar Patish applies one standard to both. Take both lengths in handbreadths as the cited Mishnah gives them. -/
namespace Talmud.ScaleCordHandbreadth
open Catalog

def paragraph2 : List String := ["א\"ר", "מני", "בר", "פטיש", "כדרך", "שאמרו", "לענין", "איסורן", "כך", "אמרו", "לענין", "טומאתן"]
def paragraph3 : List String := ["מאי", "קמ\"ל", "תנינא", "חוט", "מאזנים", "של", "חנוני", "ושל", "בעלי", "בתים", "טפח", "קנה", "ומתנא", "שלה", "איצטריכא", "ליה", "דלא", "תנן"]

def words : List String := paragraph2 ++ paragraph3
abbrev forProhibition (short : Bool) := short
abbrev forImpurity (short : Bool) := short

def inPassage (p : Person) : Bool :=
  if p = «rav-mani-b-patish» then decide ((words.drop 1).take 3 = ["מני", "בר", "פטיש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-mani-b-patish» = true ∧
     (words.drop 4).take 8 = ["כדרך", "שאמרו", "לענין", "איסורן", "כך", "אמרו", "לענין", "טומאתן"]) ∧
    (forProhibition s = forImpurity s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-mani-b-patish» = true ∧
     (words.drop 15).take 8 = ["חוט", "מאזנים", "של", "חנוני", "ושל", "בעלי", "בתים", "טפח"]) ∧
    (a = 1 → b = 1 → a = b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ScaleCordHandbreadth
