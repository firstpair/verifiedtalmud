import VerifiedTalmud.Catalog
/-! 131b:7–8. Read “such as the foreleg” literally. Collection of the named gifts from a Levite then requires precisely the premise being tested, that a Levite owes those gifts. On the alternative reading the example is first tithe. Grant the qualification for priests in Rabbi Elazar ben Azarya’s view at 131b:9. Collection can then hold regardless of the Levite’s liability for the foreleg. -/
namespace Talmud.LikeTheForelegNotTheForeleg
open Catalog

def paragraph7 : List String := ["ושאר", "מתנות", "כהונה", "כגון", "הזרוע", "והלחיים", "והקבה", "אין", "מוציאין", "אותן", "לא", "מכהן", "לכהן", "ולא", "מלוי", "ללוי", "הא", "מלוי", "לכהן", "מוציאין", "אלמא", "איקרו", "עם"]
def paragraph8 : List String := ["כגון", "הזרוע", "ולא", "זרוע", "ומאי", "ניהו", "מעשר", "ראשון"]

def words : List String := paragraph7 ++ paragraph8
def context131bp9 : List String := ["מעשר", "ראשון", "דלוי", "הוא", "כרבי", "אלעזר", "בן", "עזריה", "דתניא", "תרומה", "לכהן", "מעשר", "ראשון", "ללוי", "דברי", "ר'", "עקיבא", "ר'", "אלעזר", "בן", "עזריה", "אומר", "אף", "לכהן"]
def supportsCollection (literal firstTithe giftCollectible : Bool) :=
  if literal then giftCollectible else firstTithe
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((context131bp9.drop 17).take 7 = ["ר'", "אלעזר", "בן", "עזריה", "אומר", "אף", "לכהן"]) else
  false

theorem textualCase (tithe liable : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 16).take 7 = ["הא", "מלוי", "לכהן", "מוציאין", "אלמא", "איקרו", "עם"]) ∧
    (supportsCollection true tithe liable = true ↔ liable = true) := by
  refine ⟨by decide, ?_⟩
  cases tithe <;> cases liable <;> decide

theorem consequence (liable : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 23).take 8 = ["כגון", "הזרוע", "ולא", "זרוע", "ומאי", "ניהו", "מעשר", "ראשון"]) ∧
    (supportsCollection false true liable = true) := by
  refine ⟨by decide, ?_⟩
  cases liable <;> decide

end Talmud.LikeTheForelegNotTheForeleg
