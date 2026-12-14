import VerifiedTalmud.Catalog
/-! 43a:9–10. The first flag says the gallbladder is perforated, the second that the liver seals the hole. A perforation sealed by the liver leaves the animal kosher. Rabbi Yitzḥak son of Rabbi Yosef is taken as the catalog’s Rav Yitzḥak bar Yosef, who transmits Rabbi Yoḥanan. The first flag says the gizzard is perforated, the second that its inner lining is intact. With the lining intact the bird is kosher. -/
namespace Talmud.GallbladderSealedByTheLiver
open Catalog

def paragraph9 : List String := ["דאמר", "ר'", "יצחק", "בר'", "יוסף", "אמר", "ר'", "יוחנן", "מרה", "שניקבה", "וכבד", "סותמתה", "כשרה"]
def paragraph10 : List String := ["ואמר", "רבי", "יצחק", "בר'", "יוסף", "אמר", "ר'", "יוחנן", "ניקב", "הקורקבן", "וכיס", "שלו", "קיים", "כשר"]

def words : List String := paragraph9 ++ paragraph10
abbrev gallbladderKosher (perforated sealedByLiver : Bool) := !perforated || sealedByLiver
abbrev gizzardKosher (gizzardPierced liningIntact : Bool) := !gizzardPierced || liningIntact

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 0).take 5 = ["דאמר", "ר'", "יצחק", "בר'", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 4 = ["אמר", "ר'", "יוחנן", "מרה"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["מרה", "שניקבה", "וכבד", "סותמתה", "כשרה"]) ∧
    (gallbladderKosher p s = false ↔ p = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (g l : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 6 = ["ניקב", "הקורקבן", "וכיס", "שלו", "קיים", "כשר"]) ∧
    (gizzardKosher g l = false ↔ g = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases l <;> decide

end Talmud.GallbladderSealedByTheLiver
