import VerifiedTalmud.Catalog
/-! 112a:9–11. The first flag marks a contractor paid for finished work, the second that the employer transferred the pay to a storekeeper or money changer. Rav Sheshet rules that he does violate the prohibition even for a contractor. The flags are as before. Rav Sheshet reads the baraita as speaking of an employer who transferred the pay to a storekeeper or money changer; then he does not violate it, contractor or not. -/
namespace Talmud.ContractorWagesAndTheStorekeeper
open Catalog

def paragraph9 : List String := ["בעו", "מיניה", "מרב", "ששת", "קבלנות", "עובר", "עליו", "משום", "בל", "תלין", "או", "אין", "עובר", "משום", "בל", "תלין"]
def paragraph10 : List String := ["אומן", "קונה", "בשבח", "כלי", "והלואה", "היא", "או", "אין", "אומן", "קונה", "בשבח", "כלי", "ושכירות", "היא"]
def paragraph11 : List String := ["אמר", "להו", "רב", "ששת", "עובר", "והתניא", "אינו", "עובר", "התם", "שהמחהו", "אצל", "חנוני", "ואצל", "שולחני"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev violatesDelay (contractor transferred : Bool) : Bool := !transferred

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 30).take 4 = ["אמר", "להו", "רב", "ששת"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 30).take 5 = ["אמר", "להו", "רב", "ששת", "עובר"]) ∧
    (violatesDelay c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 38).take 6 = ["התם", "שהמחהו", "אצל", "חנוני", "ואצל", "שולחני"]) ∧
    (violatesDelay c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ContractorWagesAndTheStorekeeper
