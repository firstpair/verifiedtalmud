import VerifiedTalmud.Catalog
/-! 47b:16–17. The first flag marks that the ox entered with the courtyard owner’s permission, the second that it died after eating. Without permission he is exempt; with permission he is liable. Rava (reason 1): by giving permission he accepted the guarding of the ox, even against its choking itself. -/
namespace Talmud.PermittedEntryAndTheChokingOx
open Catalog

def paragraph16 : List String := ["ת\"ש", "הכניס", "שורו", "לחצר", "בעה\"ב", "שלא", "ברשות", "ואכל", "חטין", "והתריז", "ומת", "פטור", "ואם", "הכניס", "ברשות", "בעל", "החצר", "חייב", "ואמאי", "ה\"ל", "שלא", "יאכל"]
def paragraph17 : List String := ["אמר", "רבא", "ברשות", "אשלא", "ברשות", "קרמית", "ברשות", "שמירת", "שורו", "קבל", "עליו", "ואפי'", "חנק", "את", "עצמו:"]

def words : List String := paragraph16 ++ paragraph17
abbrev ownerOfYardLiable (permission died : Bool) : Bool := permission && died
abbrev reasonOf (p : Person) : Nat := if p = «rava» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 22).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (p d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 6 = ["ואם", "הכניס", "ברשות", "בעל", "החצר", "חייב"]) ∧
    (ownerOfYardLiable p d = true ↔ (p = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 28).take 5 = ["ברשות", "שמירת", "שורו", "קבל", "עליו"]) ∧
    (reasonOf «rava» = 1 ∧ ownerOfYardLiable true true = true ∧ ownerOfYardLiable false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermittedEntryAndTheChokingOx
