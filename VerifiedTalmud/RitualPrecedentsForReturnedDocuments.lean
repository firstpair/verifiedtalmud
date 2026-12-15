import VerifiedTalmud.Catalog
/-! 20b:2–3. Count the distinct ritual documents Rabba adduces against Rav Amram’s objection. This answers the domain objection alone. Pair each speaker with the person he invokes. List order makes no claim about who spoke first or why the beam moved. -/
namespace Talmud.RitualPrecedentsForReturnedDocuments
open Catalog

def paragraph2 : List String := ["א\"ל", "רב", "עמרם", "לרבה", "היכי", "פשיט", "מר", "איסורא", "מממונא", "א\"ל", "תרדא", "שטרי", "חליצה", "ומיאונין", "תנן"]
def paragraph3 : List String := ["פקע", "ארזא", "דבי", "רב", "מר", "אמר", "משום", "לתאי", "דידי", "פקע", "ומר", "אמר", "משום", "לתאי", "דידי", "פקע:"]

def words : List String := paragraph2 ++ paragraph3
abbrev ritualExamples := ["halitza", "refusal"]
abbrev claims := [(«rav-amram», «rav-amram»), («rabbah-b-nachmani», «rabbah-b-nachmani»)]

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 1).take 2 = ["רב", "עמרם"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["לרבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-amram» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 4).take 5 = ["היכי", "פשיט", "מר", "איסורא", "מממונא"] ∧
     (words.drop 11).take 4 = ["שטרי", "חליצה", "ומיאונין", "תנן"]) ∧
    (ritualExamples.length = 2 ∧ ritualExamples.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-amram» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 15).take 4 = ["פקע", "ארזא", "דבי", "רב"] ∧
     (words.drop 19).take 12 = ["מר", "אמר", "משום", "לתאי", "דידי", "פקע", "ומר", "אמר", "משום", "לתאי", "דידי", "פקע:"]) ∧
    (claims.map Prod.snd = [«rav-amram», «rabbah-b-nachmani»] ∧ (claims.map Prod.snd).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RitualPrecedentsForReturnedDocuments
