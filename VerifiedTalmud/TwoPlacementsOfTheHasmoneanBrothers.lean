import VerifiedTalmud.Catalog
import VerifiedTalmud.SiegeBasketExchange
import VerifiedTalmud.HasmoneanSiegeOffering
/-! 64b:5. Compare the four words naming and locating Hyrcanus and Aristobulus with the compiled text of Sotah 49b, paragraph 8. The two accounts place Hyrcanus outside and Aristobulus inside. Bava Kamma 82b, paragraph 16, preserves the names in the same order but reverses the assigned positions. This comparison makes no decision about the historical disposition. -/
namespace Talmud.TwoPlacementsOfTheHasmoneanBrothers
open Catalog

def words : List String := ["מעשה", "שבא", "[העומר]", "מגגות", "צריפין:", "תנו", "רבנן", "כשצרו", "מלכי", "בית", "חשמונאי", "זה", "על", "זה", "והיה", "הורקנוס", "מבחוץ", "ואריסטובלוס", "מבפנים", "בכל", "יום", "ויום", "היו", "משלשלין", "להן", "דינרין", "בקופה", "ומעלין", "להן", "תמידין"]

abbrev menachot1219 := (words.drop 15).take 4
abbrev sotah1219 := (Talmud.HasmoneanSiegeOffering.paragraph8.drop 14).take 4
abbrev kamma1219 := (Talmud.SiegeBasketExchange.paragraph16.drop 14).take 4
def locations1219 (row : List String) := [(«hyrcanus-the-hasmonean»,row[1]?),(«aristobulus»,row[3]?)]

def inPassage (p : Person) : Bool :=
  if p = «hyrcanus-the-hasmonean» then decide ((words.drop 15).take 1 = ["הורקנוס"]) else
  if p = «aristobulus» then decide ((words.drop 17).take 1 = ["ואריסטובלוס"]) else
  false

theorem textualCase  :
    (inPassage «hyrcanus-the-hasmonean» = true ∧
     inPassage «aristobulus» = true ∧
     (words.drop 15).take 4 = ["הורקנוס", "מבחוץ", "ואריסטובלוס", "מבפנים"]) ∧
    (menachot1219 = sotah1219 ∧ locations1219 sotah1219 = [(«hyrcanus-the-hasmonean»,some "מבחוץ"),(«aristobulus»,some "מבפנים")]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hyrcanus-the-hasmonean» = true ∧
     inPassage «aristobulus» = true ∧
     (words.drop 7).take 12 = ["כשצרו", "מלכי", "בית", "חשמונאי", "זה", "על", "זה", "והיה", "הורקנוס", "מבחוץ", "ואריסטובלוס", "מבפנים"]) ∧
    (kamma1219 = ["הורקנוס","מבפנים","ואריסטובלוס","מבחוץ"] ∧ locations1219 kamma1219 = [(«hyrcanus-the-hasmonean»,menachot1219[3]?),(«aristobulus»,menachot1219[1]?)] ∧ locations1219 kamma1219 ≠ locations1219 menachot1219) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoPlacementsOfTheHasmoneanBrothers
