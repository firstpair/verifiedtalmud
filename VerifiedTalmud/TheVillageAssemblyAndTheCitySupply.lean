import VerifiedTalmud.Catalog
/-! 4a:11. Use Sunday as day one and consider dates already known to precede Purim. Monday and Thursday are the assembly days. Rabbi Hanina explains the earlier reading by the villagers’ provision of water and food to city residents. The beneficiaries of the supply are distinct from the readers advancing their date. -/
namespace Talmud.TheVillageAssemblyAndTheCitySupply
open Catalog

def words : List String := ["אלא", "שהכפרים", "מקדימין", "ליום", "הכניסה:", "א\"ר", "חנינא", "חכמים", "הקילו", "על", "הכפרים", "להיות", "מקדימין", "ליום", "הכניסה", "כדי", "שיספקו", "מים", "ומזון", "לאחיהם", "שבכרכין"]

abbrev assembly690 (day : Nat) := day = 2 ∨ day = 5
abbrev advance690 (village : Bool) (day : Nat) := village = true ∧ assembly690 day

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 5).take 2 = ["א\"ר", "חנינא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 5 = ["אלא", "שהכפרים", "מקדימין", "ליום", "הכניסה:"]) ∧
    (advance690 true d ↔ d = 2 ∨ d = 5) := by
  refine ⟨by decide, ?_⟩
  simp [advance690,assembly690]

theorem consequence (v : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 15).take 6 = ["כדי", "שיספקו", "מים", "ומזון", "לאחיהם", "שבכרכין"]) ∧
    ((advance690 v 2 ∧ advance690 v 5) ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TheVillageAssemblyAndTheCitySupply
