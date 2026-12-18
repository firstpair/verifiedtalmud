import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 83a:3. Rava states the content of the oath. Rabbi Yehuda’s allocation requires exactly one of an oath and payment, according to whether the custodian is paid. Replacing an oath for both custodians with Rabbi Yehuda’s allocation changes the response for the paid custodian alone. -/
namespace Talmud.BrokenBarrelAndPaidCustody
open Catalog

def words : List String := ["היכי", "משתבע", "אמר", "רבא", "שבועה", "שלא", "בכוונה", "שברתיה", "ואתא", "ר'", "יהודה", "למימר", "שומר", "חנם", "ישבע", "נושא", "שכר", "ישלם", "האי", "כדיניה", "והאי", "כדיניה", "ואתא", "ר'", "אלעזר", "למימר", "אין", "גמרא", "כר\"מ", "ומיהו", "תמיה", "אני", "אם", "יכולים", "זה", "וזה", "לישבע"]

def oathAvailable (paid : Bool) := !paid
def payRequired (paid : Bool) := paid

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 24).take 1 = ["אלעזר"]) else
  if p = «rabbi-meir» then decide ((words.drop 28).take 1 = ["כר\"מ"]) else
  false

theorem textualCase (p : Bool) :
    (participant «rabbi-elazar-b-shamua» = true ∧
     participant «rabbi-meir» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 6 = ["אמר", "רבא", "שבועה", "שלא", "בכוונה", "שברתיה"] ∧
     (words.drop 12).take 6 = ["שומר", "חנם", "ישבע", "נושא", "שכר", "ישלם"]) ∧
    ((oathAvailable p || payRequired p) = true ∧ (oathAvailable p && payRequired p) = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (participant «rabbi-elazar-b-shamua» = true ∧
     participant «rabbi-meir» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 10 = ["שומר", "חנם", "ישבע", "נושא", "שכר", "ישלם", "האי", "כדיניה", "והאי", "כדיניה"]) ∧
    ((oathAvailable p, payRequired p) ≠ (true,false) ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BrokenBarrelAndPaidCustody
