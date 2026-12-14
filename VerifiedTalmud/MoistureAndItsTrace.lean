import VerifiedTalmud.Catalog
/-! 25a:26–27. The flags mark Rabbi Yosei’s view, that the urine still moistens, and that its trace is visible. On this reading the first tanna forbids while a trace is visible, and Rabbi Yosei forbids only while it moistens. The flags mark moisture and a visible trace. The Gemara concludes that both forbid only while it moistens and permit once only a trace remains. -/
namespace Talmud.MoistureAndItsTrace
open Catalog

def paragraph26 : List String := ["מאי", "נבלעו", "ומאי", "לא", "נבלעו", "דקאמר", "ת\"ק", "אילימא", "נבלעו", "דאין", "מטפיחין", "לא", "נבלעו", "דמטפיחין", "ואתא", "ר'", "יוסי", "למימר", "כ\"ז", "שמטפיחין", "הוא", "דאסור", "הא", "רשומן", "ניכר", "שרי", "היינו", "ת\"ק", "אלא", "נבלעו", "דאין", "רשומן", "ניכר", "לא", "נבלעו", "דרשומן", "ניכר", "ואתא", "ר'", "יוסי", "למימר", "כ\"ז", "שמטפיחין", "הוא", "דאסור", "הא", "רשומן", "ניכר", "שרי"]
def paragraph27 : List String := ["לא", "דכ\"ע", "כ\"ז", "שמטפיחין", "הוא", "דאסור", "הא", "רשומן", "ניכר", "שרי"]

def words : List String := paragraph26 ++ paragraph27
abbrev forbids (yoseView moist trace : Bool) : Bool := moist || (!yoseView && trace)
abbrev everyone (moist trace : Bool) : Bool := moist && (trace || !trace)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 14).take 4 = ["ואתא", "ר'", "יוסי", "למימר"]) else
  false

theorem textualCase (y t : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 28).take 9 = ["אלא", "נבלעו", "דאין", "רשומן", "ניכר", "לא", "נבלעו", "דרשומן", "ניכר"]) ∧
    (forbids false false true = true ∧ forbids true false true = false ∧ forbids y true t = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 4 = ["הא", "רשומן", "ניכר", "שרי"]) ∧
    (everyone false t = false ∧ everyone true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MoistureAndItsTrace
