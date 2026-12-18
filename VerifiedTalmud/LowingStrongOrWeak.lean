import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 38a:5–6. The first flag says the animal lows, the second that its voice is strong. Rabbi Meir (ר״מ) says lowing is not a convulsion; the Gemara applies this to a weak voice. A strong voice is a convulsion, a weak one is not. -/
namespace Talmud.LowingStrongOrWeak
open Catalog

def paragraph5 : List String := ["מיתיבי", "ר'", "יוסי", "אומר", "היה", "ר\"מ", "אומר", "גועה", "בשעת", "שחיטה", "אין", "זה", "פירכוס", "ר\"א", "ברבי", "יוסי", "אומר", "משמו", "אפילו", "הטילה", "ריעי", "וכשכשה", "בזנבה", "אין", "זה", "פירכוס", "קשיא", "גועה", "אגועה", "קשיא", "ריעי", "אריעי"]
def paragraph6 : List String := ["גועה", "אגועה", "לא", "קשיא", "הא", "דעבי", "קלה", "הא", "דעמי", "קלה", "ריעי", "אריעי", "נמי", "לא", "קשיא", "כאן", "בשותתת", "כאן", "במתרזת"]

def words : List String := paragraph5 ++ paragraph6
abbrev convulsion (lowing strongVoice : Bool) : Bool := lowing && strongVoice

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["ר'", "יוסי"]) else
  if p = «rabbi-meir» then decide ((words.drop 5).take 1 = ["ר\"מ"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((paragraph5.drop 13).take 3 = ["ר\"א", "ברבי", "יוסי"]) else
  false

theorem textualCase  :
    (participant «rabbi-elazar-b-yose» = true) ∧
    ((inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 6 = ["גועה", "בשעת", "שחיטה", "אין", "זה", "פירכוס"]) ∧
    (convulsion true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (participant «rabbi-elazar-b-yose» = true) ∧
    ((inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 36).take 6 = ["הא", "דעבי", "קלה", "הא", "דעמי", "קלה"]) ∧
    (convulsion a b = true ↔ (a = true ∧ b = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LowingStrongOrWeak
