import VerifiedTalmud.Catalog
/-! 106b:11. A true flag records that the lion has been brought into its cage. Use ordered instants for a moment during the pursuit and the moment of caging. -/
namespace Talmud.LionIntoCage
open Catalog

def words : List String := ["גמ׳", "א\"ר", "ירמיה", "בר", "אבא", "אמר", "שמואל", "הצד", "ארי", "בשבת", "אינו", "חייב", "עד", "שיכניסנו", "לגורזקי", "שלו:"]

abbrev liable (caged : Bool) := caged

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 2).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 9 = ["הצד", "ארי", "בשבת", "אינו", "חייב", "עד", "שיכניסנו", "לגורזקי", "שלו:"]) ∧
    (liable c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t c : Nat) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 4 = ["אינו", "חייב", "עד", "שיכניסנו"]) ∧
    (t < c → ¬ c ≤ t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LionIntoCage
