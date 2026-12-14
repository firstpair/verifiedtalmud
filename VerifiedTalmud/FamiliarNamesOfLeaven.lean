import VerifiedTalmud.Catalog
/-! 43a:4–5. The flags record that a person recognizes the name and that the food contains grain. The model covers avoidance through recognition only. He recognized the name kutaḥ. Given recognition, avoidance follows the content of the food. -/
namespace Talmud.FamiliarNamesOfLeaven
open Catalog

def paragraph4 : List String := ["זה", "הכלל", "כל", "שהוא", "ממין", "דגן:", "תניא", "א\"ר", "יהושע", "וכי", "מאחר", "ששנינו", "כל", "שהוא", "מין", "דגן", "הרי", "זה", "עובר", "בפסח", "למה", "מנו", "חכמים", "את", "אלו", "כדי", "שיהא", "רגיל", "בהן", "ובשמותיהן"]
def paragraph5 : List String := ["כי", "הא", "דההוא", "בר", "מערבא", "איקלע", "לבבל", "הוה", "בישרא", "בהדיה", "אמר", "להו", "קריבו", "לי", "מתכילתא", "שמע", "דקאמרי", "קריבו", "ליה", "כותח", "כיון", "דשמע", "כותח", "פירש:"]

def words : List String := paragraph4 ++ paragraph5
abbrev abstains (knowsName containsGrain : Bool) := knowsName && containsGrain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 8).take 1 = ["יהושע"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 25).take 5 = ["כדי", "שיהא", "רגיל", "בהן", "ובשמותיהן"]) ∧
    (abstains k true = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 50).take 4 = ["כיון", "דשמע", "כותח", "פירש:"]) ∧
    (abstains true g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.FamiliarNamesOfLeaven
