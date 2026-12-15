import VerifiedTalmud.Catalog
/-! 21a:11–12. The numbers are kavs and cubits. One kav spread over four cubits. The first flag marks produce that fell, the second produce set down. Fallen produce would be his in any amount, placed produce in none; so the measure must concern another case. Rabbi Yitzḥak is the Amora of that name. -/
namespace Talmud.KavInFourCubits
open Catalog

def paragraph11 : List String := ["גמ׳", "מצא", "פירות", "מפוזרין", "וכמה", "א\"ר", "יצחק", "קב", "בארבע", "אמות"]
def paragraph12 : List String := ["היכי", "דמי", "אי", "דרך", "נפילה", "אפילו", "טובא", "נמי", "ואי", "דרך", "הינוח", "אפילו", "בציר", "מהכי", "נמי", "לא"]

def words : List String := paragraph11 ++ paragraph12
abbrev finderKeeps (kavs cubits : Nat) : Bool := kavs * 4 ≤ cubits
abbrev ownerless (fallen placed : Bool) : Bool := fallen && !placed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 6).take 1 = ["יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 7).take 3 = ["קב", "בארבע", "אמות"]) ∧
    (finderKeeps 1 4 = true ∧ finderKeeps 2 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 12).take 6 = ["אי", "דרך", "נפילה", "אפילו", "טובא", "נמי"]) ∧
    (ownerless true false = true ∧ ownerless false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KavInFourCubits
