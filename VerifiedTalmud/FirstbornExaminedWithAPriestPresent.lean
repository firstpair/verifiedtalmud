import VerifiedTalmud.Catalog
/-! 8b:8. The first flag marks an owner who is a priest, the second a priest present at the examination. For an Israelite owner a priest must be present. The flags are as before. With a priest present the examination may proceed, whoever the owner. -/
namespace Talmud.FirstbornExaminedWithAPriestPresent
open Catalog

def words : List String := ["ומי", "שרי", "חכם", "הכי", "והא", "אמר", "רב", "אין", "רואין", "בכור", "לישראל", "אלא", "א\"כ", "כהן", "עמו"]

abbrev mayExamine (ownerIsPriest priestPresent : Bool) : Bool := ownerIsPriest || priestPresent

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 3 = ["והא", "אמר", "רב"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["אין", "רואין", "בכור", "לישראל"]) ∧
    (mayExamine false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 13).take 2 = ["כהן", "עמו"]) ∧
    (mayExamine o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.FirstbornExaminedWithAPriestPresent
