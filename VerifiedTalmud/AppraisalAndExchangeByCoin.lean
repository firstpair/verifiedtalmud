import VerifiedTalmud.Catalog
/-! 46a:9–10. Assume a qualifying medium and test the acquisition trigger. The identification of that medium with a coin is a proposed inference. Rav Yehuda’s reply begins here. Test the appraisal qualification explained on 46b with a coin whose value needs no appraisal. -/
namespace Talmud.AppraisalAndExchangeByCoin
open Catalog

def paragraph9 : List String := ["ת\"ש", "כל", "הנעשה", "דמים", "באחר", "כיון", "שזכה", "זה", "נתחייב", "זה", "בחליפין", "כל", "הנעשה", "דמים", "באחר", "מאי", "ניהו", "מטבע", "ושמע", "מינה", "מטבע", "נעשה", "חליפין"]
def paragraph10 : List String := ["אמר", "רב", "יהודה", "ה\"ק"]

def words : List String := paragraph9 ++ paragraph10
abbrev inScope (requiresAppraisal appraised : Bool) := !requiresAppraisal || appraised
abbrev binds (inRule acquired : Bool) := inRule && acquired

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 23).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 6 = ["כיון", "שזכה", "זה", "נתחייב", "זה", "בחליפין"] ∧
     (words.drop 15).take 3 = ["מאי", "ניהו", "מטבע"]) ∧
    (binds true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (q : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 18).take 5 = ["ושמע", "מינה", "מטבע", "נעשה", "חליפין"] ∧
     (words.drop 23).take 4 = ["אמר", "רב", "יהודה", "ה\"ק"]) ∧
    (binds (inScope q false) true = false ↔ q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.AppraisalAndExchangeByCoin
