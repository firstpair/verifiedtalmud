import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36a:4. The first flag marks hearsay and the second a case about a firstborn animal. Mareimar’s nickname for him is recorded in the same line. Count an eyewitness as one link and a witness who heard from him as one more. -/
namespace Talmud.YeimarPermitsFirstborn
open Catalog

def words : List String := ["רב", "יימר", "אכשר", "עד", "מפי", "עד", "בבכור", "קרי", "עליה", "מרימר", "יימר", "שרי", "בוכרא", "והלכתא", "עד", "מפי", "עד", "כשר", "לעדות", "בכור"]

abbrev accepted (hearsay firstborn : Bool) := !hearsay || firstborn

def inPassage (p : Person) : Bool :=
  if p = «rav-yeimar» then decide ((words.drop 0).take 2 = ["רב", "יימר"]) else
  if p = «mareimar» then decide ((words.drop 9).take 1 = ["מרימר"]) else
  false

theorem textualCase (h f : Bool) :
    (inPassage «rav-yeimar» = true ∧
     inPassage «mareimar» = true ∧
     (words.drop 0).take 7 = ["רב", "יימר", "אכשר", "עד", "מפי", "עד", "בבכור"] ∧
     (words.drop 7).take 6 = ["קרי", "עליה", "מרימר", "יימר", "שרי", "בוכרא"]) ∧
    (accepted h f = false ↔ h = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem consequence (d h : Nat) :
    (inPassage «rav-yeimar» = true ∧
     inPassage «mareimar» = true ∧
     (words.drop 13).take 7 = ["והלכתא", "עד", "מפי", "עד", "כשר", "לעדות", "בכור"]) ∧
    (d = 1 → h = d + 1 → h = 2 ∧ d < h) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YeimarPermitsFirstborn
