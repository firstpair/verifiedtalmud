import VerifiedTalmud.Catalog
/-! 81b:8. Read residence as including a private visit. In Rav Assi’s list only the sister has the shorter permission without a listed permission for residence. Absence from the list is not itself a ruling. Apply the general exclusion in Shmuel’s reply to these three relationships. The explicit residence list is a proper subset of the three cases of disagreement on a visit. -/
namespace Talmud.AssiAndTwoKindsOfPermission
open Catalog

def words : List String := ["מתייחד", "אדם", "עם", "אמו", "אמר", "רב", "יהודה", "אמר", "רב", "אסי", "מתייחד", "אדם", "עם", "אחותו", "ודר", "עם", "אמו", "ועם", "בתו", "כי", "אמרה", "קמיה", "דשמואל", "אמר", "אסור", "להתייחד", "עם", "כל", "עריות", "שבתורה", "ואפילו", "עם", "בהמה"]

inductive Kin where
 | sister | mother | daughter
 deriving DecidableEq
def listed (k : Kin) (reside : Bool) := !reside || k != .sister

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["רב", "יהודה"]) else
  if p = «rav-assi» then decide ((words.drop 8).take 2 = ["רב", "אסי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 1 = ["דשמואל"]) else
  false

theorem textualCase (k : Kin) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 9 = ["מתייחד", "אדם", "עם", "אחותו", "ודר", "עם", "אמו", "ועם", "בתו"]) ∧
    (listed k false ≠ listed k true ↔ k = .sister) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 6 = ["אסור", "להתייחד", "עם", "כל", "עריות", "שבתורה"] ∧
     (words.drop 10).take 9 = ["מתייחד", "אדם", "עם", "אחותו", "ודר", "עם", "אמו", "ועם", "בתו"]) ∧
    (([Kin.sister,.mother,.daughter].filter fun k => listed k false != false) = [.sister,.mother,.daughter] ∧ ([Kin.sister,.mother,.daughter].filter fun k => listed k true) = [.mother,.daughter]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AssiAndTwoKindsOfPermission
