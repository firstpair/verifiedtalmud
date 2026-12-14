import VerifiedTalmud.Catalog
/-! 175a:3–4. The first flag marks a written loan. The second marks collection from heirs or buyers. The second flag marks his instruction “give.” -/
namespace Talmud.OralLoanAndCertifiedDeed
open Catalog

def paragraph3 : List String := ["מכלל", "דרב", "ושמואל", "דלא", "נקיט", "שטרא", "אמר", "תנו", "נותנין", "מלוה", "על", "פה", "הוה", "ורב", "ושמואל", "דאמרי", "תרוייהו", "מלוה", "על", "פה", "אינו", "גובה", "לא", "מן", "היורשין", "ולא", "מן", "הלקוחות"]
def paragraph4 : List String := ["אלא", "אמר", "רב", "נחמן", "אידי", "ואידי", "דנקיט", "שטרא", "ולא", "קשיא", "הא", "דמקויים", "הא", "דלא", "מקויים", "אמר", "תנו", "קיימיה", "לשטריה", "לא", "אמר", "תנו", "לא", "קיימיה", "לשטריה"]

def words : List String := paragraph3 ++ paragraph4
abbrev collects (written fromHeirsOrBuyers : Bool) := written || !fromHeirsOrBuyers
abbrev confirmed (certified saidGive : Bool) := certified || saidGive

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 13).take 3 = ["ורב", "ושמואל", "דאמרי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 3 = ["ורב", "ושמואל", "דאמרי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 28).take 4 = ["אלא", "אמר", "רב", "נחמן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 11 = ["מלוה", "על", "פה", "אינו", "גובה", "לא", "מן", "היורשין", "ולא", "מן", "הלקוחות"]) ∧
    (collects false h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 43).take 10 = ["אמר", "תנו", "קיימיה", "לשטריה", "לא", "אמר", "תנו", "לא", "קיימיה", "לשטריה"]) ∧
    (confirmed false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.OralLoanAndCertifiedDeed
