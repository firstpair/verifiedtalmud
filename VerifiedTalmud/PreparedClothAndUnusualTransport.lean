import VerifiedTalmud.Catalog
/-! 133a:20. Model the alternatives in this anonymous mishnah. A prepared cloth is already available. A newly made pouch is independently excluded. The permission to bring the cloth on a finger extends even to another courtyard. Test existence of a permitted option. -/
namespace Talmud.PreparedClothAndUnusualTransport
open Catalog

def words : List String := ["ואין", "עושין", "לה", "חלוק", "לכתחילה", "אבל", "כורך", "עליה", "סמרטוט", "אם", "לא", "התקין", "מע\"ש", "כורך", "על", "אצבעו", "ומביא", "ואפי'", "מחצר", "אחרת:"]

abbrev cloth2089 (newPouch ready worn : Bool) := !newPouch && (ready || worn)

theorem textualCase (p r : Bool) :
    ((words.drop 0).take 9 = ["ואין", "עושין", "לה", "חלוק", "לכתחילה", "אבל", "כורך", "עליה", "סמרטוט"] ∧
     (words.drop 13).take 4 = ["כורך", "על", "אצבעו", "ומביא"]) ∧
    (cloth2089 p r true ≠ cloth2089 p r false ↔ p = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

theorem consequence (p : Bool) :
    ((words.drop 9).take 11 = ["אם", "לא", "התקין", "מע\"ש", "כורך", "על", "אצבעו", "ומביא", "ואפי'", "מחצר", "אחרת:"]) ∧
    ((∃ w, cloth2089 p false w = true) ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PreparedClothAndUnusualTransport
