import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55b:17. Test only the logical inference at issue in the report by Ḥiyya bar Gurya. Separate the introduced material from tears. The final response assigns them different predicates. Treat the claims in this exchange as independent Boolean inputs. Mutual implication requires agreement of the two claims. This makes no physiological assertion. -/
namespace Talmud.TheSubstanceAndTheTears
open Catalog

def words : List String := ["ואמר", "רב", "חייא", "בר", "גוריא", "מ\"ט", "דרב", "דלא", "אמר", "האי", "מאן", "דבעי", "דלימות", "הואיל", "ויכול", "לגוררן", "ולהוציאן", "דרך", "הפה", "ורב", "נהי", "דזיהרא", "נפיק", "דמעתא", "גופא", "לא", "נפיק"]


def transfers (introduced own : Bool) := !introduced || own

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-bar-gurya» then decide ((words.drop 1).take 4 = ["רב", "חייא", "בר", "גוריא"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["מ\"ט", "דרב"]) else
  false

theorem theCounterexample (a b : Bool) :
    (inPassage «rav-hiyya-bar-gurya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 6 = ["רב", "חייא", "בר", "גוריא", "מ\"ט", "דרב"] ∧
     (words.drop 19).take 8 = ["ורב", "נהי", "דזיהרא", "נפיק", "דמעתא", "גופא", "לא", "נפיק"]) ∧
    (transfers a b = false ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem exchangeOfRoles (a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 20).take 7 = ["נהי", "דזיהרא", "נפיק", "דמעתא", "גופא", "לא", "נפיק"]) ∧
    ((transfers a b && transfers b a) = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheSubstanceAndTheTears
