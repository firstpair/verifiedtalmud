import VerifiedTalmud.Catalog
/-! 85a:14. A true flag means she has taken the oath. The opponent hopes she will be ashamed and admit. The outcomes differ exactly when the oath is taken in one and not the other. -/
namespace Talmud.ConditionalOathCertificate
open Catalog

def words : List String := ["ההיא", "איתתא", "דאיחייבא", "שבועה", "בי", "דינא", "דרב", "ביבי", "בר", "אביי", "אמר", "להו", "ההוא", "בע\"ד", "תיתי", "ותישתבע", "במתא", "אפשר", "דמיכספא", "ומודיא", "אמרה", "להו", "כתבו", "לי", "זכוותא", "דכי", "משתבענא", "יהבי", "לי", "אמר", "להו", "רב", "ביבי", "בר", "אביי", "כתבו", "לה"]

abbrev collects (swore : Bool) := swore

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 7).take 3 = ["ביבי", "בר", "אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 25).take 4 = ["דכי", "משתבענא", "יהבי", "לי"]) ∧
    (collects s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 17).take 3 = ["אפשר", "דמיכספא", "ומודיא"]) ∧
    (collects a ≠ collects b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ConditionalOathCertificate
