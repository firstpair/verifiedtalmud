import VerifiedTalmud.Catalog
/-! 36b:11–12. On the first reading redeeming permits and testifying forbids, so a redeemer who also testifies would be barred. After the explanation one who redeemed her may marry her even if he testifies, and one who only testifies may not. Rabbi Yehuda forbids both; his view is not modelled. -/
namespace Talmud.RedeemerWhoTestifies
open Catalog

def paragraph11 : List String := ["וסבר", "ר\"י", "בקדושתה", "קיימה", "והתניא", "הפודה", "את", "השבויה", "ישאנה", "מעיד", "בה", "לא", "ישאנה", "ר'", "יהודה", "אומר", "בין", "כך", "ובין", "כך", "לא", "ישאנה", "הא", "גופה", "קשיא", "אמרת", "הפודה", "את", "השבויה", "ישאנה", "והדר", "תנא", "מעיד", "בה", "לא", "ישאנה", "משום", "דמעיד", "בה", "לא", "ישאנה"]
def paragraph12 : List String := ["הא", "לא", "קשיא", "הכי", "קאמר", "הפודה", "את", "השבויה", "ומעיד", "בה", "ישאנה", "מעיד", "בה", "כדי", "לא", "ישאנה"]

def words : List String := paragraph11 ++ paragraph12
abbrev naive (redeemed testified : Bool) := redeemed && !testified
abbrev resolved (redeemed testified : Bool) := redeemed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 6 = ["יהודה", "אומר", "בין", "כך", "ובין", "כך"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 5 = ["משום", "דמעיד", "בה", "לא", "ישאנה"]) ∧
    (naive true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 46).take 11 = ["הפודה", "את", "השבויה", "ומעיד", "בה", "ישאנה", "מעיד", "בה", "כדי", "לא", "ישאנה"]) ∧
    (resolved true t = true ∧ resolved false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RedeemerWhoTestifies
