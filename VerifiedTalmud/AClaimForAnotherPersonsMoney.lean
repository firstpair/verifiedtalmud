import VerifiedTalmud.Catalog
/-! 33b:7. For this oath of testimony assume the other liability conditions. Neither a priestly nor a Levitical status claim passes the monetary requirement, even with standing. A monetary claimant passes both. Shmuel supplies authorization. In the movables case assume the authorization is obtained when available and apply the reported distinction between denial and acknowledgment. -/
namespace Talmud.AClaimForAnotherPersonsMoney
open Catalog

def words : List String := ["גמ׳", "טעמא", "דאיש", "פלוני", "כהן", "דאיש", "פלוני", "לוי", "הא", "מנה", "לפלוני", "ביד", "פלוני", "חייבין", "הא", "קתני", "סיפא", "עד", "שישמעו", "מפי", "התובע"]

def context33bp8 : List String := ["אמר", "שמואל", "בבא", "בהרשאה", "והאמרי", "נהרדעי", "לא", "כתבינן", "אורכתא", "אמטלטלי", "ה\"מ", "היכא", "דכפריה", "אבל", "לא", "כפריה", "כתבינן"]
def qualifies (monetary owner delegated : Bool) := monetary && (owner || delegated)
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context33bp8.drop 0).take 4 = ["אמר", "שמואל", "בבא", "בהרשאה"]) else
  false

theorem textualCase (o a : Bool) :
    ((words.drop 1).take 7 = ["טעמא", "דאיש", "פלוני", "כהן", "דאיש", "פלוני", "לוי"] ∧
     (words.drop 8).take 6 = ["הא", "מנה", "לפלוני", "ביד", "פלוני", "חייבין"]) ∧
    (qualifies false o a = false ∧ qualifies true true a = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

theorem consequence (denied : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 4 = ["עד", "שישמעו", "מפי", "התובע"]) ∧
    (((context33bp8.drop 10).take 7 = ["ה\"מ", "היכא", "דכפריה", "אבל", "לא", "כפריה", "כתבינן"]) ∧ (qualifies true false (!denied) = true ↔ denied = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases denied <;> decide

end Talmud.AClaimForAnotherPersonsMoney
