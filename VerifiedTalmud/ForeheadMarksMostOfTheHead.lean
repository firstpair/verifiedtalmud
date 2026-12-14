import VerifiedTalmud.Catalog
/-! 46b:7–8. Code 0 stands for a human and 1 for an animal. Humans are not derived from animals, which lack a vestibule, and animals are not derived from humans, whose face is significant; each derivation runs only within its own kind. The mishna in Nidda: once most of the head emerges, and most of the head is from the forehead. The flags mark most of the head and the forehead. Since this is already taught, the Gemara concludes that Shmuel is refuted. -/
namespace Talmud.ForeheadMarksMostOfTheHead
open Catalog

def paragraph7 : List String := ["בהמה", "מאדם", "לא", "ילפא", "משום", "דחשיב", "פרצוף", "פנים", "דידיה"]
def paragraph8 : List String := ["הא", "נמי", "תנינא", "יצא", "כדרכו", "משיצא", "רוב", "ראשו", "ואיזהו", "רוב", "ראשו", "משתצא", "פדחתו", "תיובתא", "דשמואל", "תיובתא"]

def words : List String := paragraph7 ++ paragraph8
abbrev learnsFrom (target source : Nat) : Bool := target == source
abbrev born (mostOfHead foreheadOut : Bool) := mostOfHead || foreheadOut

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 2 = ["תיובתא", "דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["בהמה", "מאדם", "לא", "ילפא"]) ∧
    (learnsFrom 1 0 = false ∧ learnsFrom 0 1 = false ∧ learnsFrom 1 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 3 = ["משיצא", "רוב", "ראשו"]) ∧
    (born m f = false ↔ m = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.ForeheadMarksMostOfTheHead
