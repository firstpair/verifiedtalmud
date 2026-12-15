import VerifiedTalmud.Catalog
/-! 7a:21. The first flag says she died in labor, the second that it is Shabbat. Rav Naḥman says in Shmuel’s name that one brings a knife even on Shabbat and cuts her open to bring out the child. Cutting her body is no Shabbat labor that needs a dispensation; the Gemara asks what he is doing that requires a ruling. On a weekday it is allowed in any case. -/
namespace Talmud.CuttingOpenAWomanWhoDiedInLabor
open Catalog

def words : List String := ["א\"ר", "נחמן", "אמר", "שמואל", "האשה", "שישבה", "על", "המשבר", "ומתה", "בשבת", "מביאין", "סכין", "ומקרעים", "את", "כריסה", "ומוציאין", "את", "הוולד", "פשיטא", "מאי", "עביד"]

abbrev cutOpen (diedInLabor onShabbat : Bool) : Bool := diedInLabor || !onShabbat

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 1 = ["נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 11 = ["האשה", "שישבה", "על", "המשבר", "ומתה", "בשבת", "מביאין", "סכין", "ומקרעים", "את", "כריסה"]) ∧
    (cutOpen true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 3 = ["פשיטא", "מאי", "עביד"]) ∧
    (cutOpen d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CuttingOpenAWomanWhoDiedInLabor
