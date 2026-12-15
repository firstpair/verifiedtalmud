import VerifiedTalmud.Catalog
/-! 55a:8–9. Preserve the two alternative attributions of the objection. False selects the reply that explains the wording by its parallel with the opening clause. Follow the aligned distinction between the cut and the perforation, tracking the animal separately from the severed pieces. -/
namespace Talmud.TwoRepliesAboutTheSpleen
open Catalog

def paragraph8 : List String := ["מתיב", "רבי", "יוסי", "בר", "אבין", "ואיתימא", "ר'", "יוסי", "בר", "זבידא", "חותך", "מעובר", "שבמעיה", "מותר", "באכילה", "מן", "הטחול", "ומן", "הכליות", "אסור", "באכילה", "הא", "בהמה", "גופא", "שריא"]
def paragraph9 : List String := ["הוא", "הדין", "דאפילו", "בהמה", "נמי", "אסירא", "איידי", "דתנא", "רישא", "מותר", "באכילה", "תנא", "נמי", "סיפא", "אסור", "באכילה", "ואיבעית", "אימא", "ניקב", "לחוד", "ונחתך", "לחוד:"]

def words : List String := paragraph8 ++ paragraph9
abbrev animalPermitted (distinguish cut : Bool) := distinguish && cut

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 1).take 4 = ["רבי", "יוסי", "בר", "אבין"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 6).take 4 = ["ר'", "יוסי", "בר", "זבידא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 21).take 4 = ["הא", "בהמה", "גופא", "שריא"] ∧
     (words.drop 25).take 6 = ["הוא", "הדין", "דאפילו", "בהמה", "נמי", "אסירא"]) ∧
    (animalPermitted d true = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 41).take 6 = ["ואיבעית", "אימא", "ניקב", "לחוד", "ונחתך", "לחוד:"]) ∧
    (animalPermitted true c ≠ animalPermitted false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoRepliesAboutTheSpleen
