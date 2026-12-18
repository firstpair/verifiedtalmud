import VerifiedTalmud.Catalog
import VerifiedTalmud.ExemptEvenForASlightBlemish
/-! 3a:19. The questioner was absent. Check the start of Rabbi Asi’s answer on 3b, which names Rabbi Yoḥanan and mentions even a slight blemish. Use the reported firstborn rule in 3b:1–2. In the example with a slight blemish on removal, the relevant ownership share is decisive. -/
namespace Talmud.AsiReportsTheStudyHallDiscussion
open Catalog

def words : List String := ["ר'", "אלעזר", "לא", "על", "לבי", "מדרשא", "אשכחיה", "לרבי", "אסי", "א\"ל", "מאי", "אמור", "רבנן", "בי", "מדרשא", "א\"ל"]

abbrev reply1341 := Talmud.ExemptEvenForASlightBlemish.paragraph1
abbrev exempt1341 := Talmud.ExemptEvenForASlightBlemish.exempt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["ר'", "אלעזר"]) else
  if p = «rabbi-assi» then decide ((words.drop 7).take 2 = ["לרבי", "אסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 2).take 4 = ["לא", "על", "לבי", "מדרשא"] ∧
     (words.drop 10).take 5 = ["מאי", "אמור", "רבנן", "בי", "מדרשא"]) ∧
    (reply1341.take 7 = ["הכי","אמר","רבי","יוחנן","אפי'","מום","קל"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (share : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 15).take 1 = ["א\"ל"]) ∧
    (exempt1341 share true = true ↔ share = true) := by
  refine ⟨by decide, ?_⟩
  cases share <;> decide

end Talmud.AsiReportsTheStudyHallDiscussion
