import VerifiedTalmud.Catalog
/-! 167b:4–5. The first flag says the document binds two sides (betrothal, sharecropping), the second that it is a court document. Such contracts are written only with both parties’ consent. Rabban Shimon ben Gamliel, the Tanna of the mishna (taken as the second of that name), has two copies written, one for each party; the first tanna implies one. -/
namespace Talmud.ArbitrationDocumentsForBothParties
open Catalog

def paragraph4 : List String := ["אין", "כותבין", "שטר", "אריסות", "וקבלנות", "אלא", "מדעת", "שניהם", "והמקבל", "נותן", "שכר"]
def paragraph5 : List String := ["אין", "כותבין", "שטרי", "בירורין", "וכל", "מעשה", "ב\"ד", "אלא", "מדעת", "שניהם", "ושניהם", "נותנין", "שכר", "רשב\"ג", "אומר", "לשניהם", "כותבין", "שנים", "לזה", "לעצמו", "ולזה", "לעצמו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev needsBoth (twoSided courtDoc : Bool) : Bool := twoSided || courtDoc
abbrev copies (rsbgView : Bool) : Nat := if rsbgView then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 24).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 8 = ["אין", "כותבין", "שטר", "אריסות", "וקבלנות", "אלא", "מדעת", "שניהם"]) ∧
    (needsBoth true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 26).take 7 = ["לשניהם", "כותבין", "שנים", "לזה", "לעצמו", "ולזה", "לעצמו:"]) ∧
    (copies true = 2 ∧ copies false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArbitrationDocumentsForBothParties
