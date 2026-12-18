import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 22a:14. For one physical ox the threshold in Rabbi Yitzḥak’s argument is reached exactly under the special treatment of the disqualified offering. One ox in the special case supplies the same legal count as two ordinary bodies. The ordinary count for one would fall short. -/
namespace Talmud.OneOxAndTwoLegalBodies
open Catalog

def words : List String := ["אמר", "רבי", "הושעיא", "המרביע", "שור", "פסולי", "המוקדשים", "לוקה", "שנים", "אמר", "רבי", "יצחק", "המנהיג", "בשור", "פסולי", "המוקדשים", "לוקה", "שהרי", "גוף", "אחד", "הוא", "ועשאו", "הכתוב", "כשני", "גופים:"]

def treatedAs (bodies : Nat) (disqualified : Bool) := if disqualified then 2 * bodies else bodies
def pairTest (bodies : Nat) (disqualified : Bool) := decide (2 ≤ treatedAs bodies disqualified)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 10).take 2 = ["רבי", "יצחק"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 1).take 2 = ["רבי", "הושעיא"]) else
  false

theorem textualCase (d : Bool) :
    (participant «rabbi-oshaya» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     (words.drop 9).take 16 = ["אמר", "רבי", "יצחק", "המנהיג", "בשור", "פסולי", "המוקדשים", "לוקה", "שהרי", "גוף", "אחד", "הוא", "ועשאו", "הכתוב", "כשני", "גופים:"]) ∧
    (pairTest 1 d = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (participant «rabbi-oshaya» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     (words.drop 17).take 8 = ["שהרי", "גוף", "אחד", "הוא", "ועשאו", "הכתוב", "כשני", "גופים:"]) ∧
    (treatedAs 1 true = treatedAs 2 false ∧ pairTest 1 false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneOxAndTwoLegalBodies
