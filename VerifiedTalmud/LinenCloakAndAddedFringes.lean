import VerifiedTalmud.Catalog
/-! 41a:3–5. The first flag marks a cloak in which a minor can cover his head and most of his body, the second wool threads in the fringes; wool may go on the linen only when the cloak is obligated. The first flag marks an obligated garment, the second that the fringes were added to a garment already fringed; such an addition is exempt from the prohibition, as Rabbi Zeira also implied. -/
namespace Talmud.LinenCloakAndAddedFringes
open Catalog

def paragraph3 : List String := ["ואמר", "רב", "נחמן", "בר", "יצחק", "וכן", "לענין", "סדין", "בציצית"]
def paragraph4 : List String := ["אלא", "מאי", "פטורה", "הטיל", "למוטלת"]
def paragraph5 : List String := ["והא", "אמרה", "רבי", "זירא", "חדא", "זימנא", "חדא", "מכלל", "דחבירתה", "איתמר"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev woolFringesOnLinen (coversMinor woolThreads : Bool) := coversMinor || !woolThreads
abbrev diverseKindsViolated (garmentObligated addedToFringed : Bool) := !garmentObligated && !addedToFringed

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 5 = ["ואמר", "רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-zera» then decide ((words.drop 16).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 5).take 4 = ["וכן", "לענין", "סדין", "בציצית"]) ∧
    (woolFringesOnLinen c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 9).take 5 = ["אלא", "מאי", "פטורה", "הטיל", "למוטלת"]) ∧
    (diverseKindsViolated o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.LinenCloakAndAddedFringes
