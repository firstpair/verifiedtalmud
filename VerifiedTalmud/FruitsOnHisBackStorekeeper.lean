import VerifiedTalmud.Catalog
/-! 48a:3–4. Only when the fruits lie piled between them and both claim them; if the buyer slung them on his back, the one claiming from another bears the proof. Rabbi Yehuda is the Tanna Rabbi Yehuda bar Il’ai. Fruit spoils, so the storekeeper would not delay payment; coins do not, so one might say the Rabbis concede to Rabbi Yehuda there. -/
namespace Talmud.FruitsOnHisBackStorekeeper
open Catalog

def paragraph3 : List String := ["אמר", "לחנוני", "תן", "לי", "בדינר", "פירות", "כו':", "תניא", "א\"ר", "יהודה", "אימתי", "בזמן", "שהפירות", "צבורין", "ומונחין", "ושניהן", "עוררין", "עליהן", "אבל", "הפשילן", "בקופתו", "לאחוריו", "המע\"ה:"]
def paragraph4 : List String := ["אמר", "לשולחני", "תן", "לי", "כו':", "וצריכא", "אשמעינן", "הא", "קמייתא", "בהך", "קא", "אמרי", "רבנן", "משום", "דפירי", "עבידי", "דמרקבי", "וכיון", "דמרקבי", "לא", "משהו", "ליה", "אבל", "מעות", "דלא", "מרקבי", "אימא", "מודו", "ליה", "לרבי", "יהודה"]

def words : List String := paragraph3 ++ paragraph4
abbrev bothSwear (piledBetween takenAway : Bool) : Bool := piledBetween && !takenAway
abbrev mightConcede (spoils yehudaCase : Bool) : Bool := !spoils && yehudaCase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 52).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 5 = ["אבל", "הפשילן", "בקופתו", "לאחוריו", "המע\"ה:"]) ∧
    (bothSwear true false = true ∧ bothSwear p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 9 = ["אבל", "מעות", "דלא", "מרקבי", "אימא", "מודו", "ליה", "לרבי", "יהודה"]) ∧
    (mightConcede false true = true ∧ mightConcede true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FruitsOnHisBackStorekeeper
