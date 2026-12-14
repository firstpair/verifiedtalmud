import VerifiedTalmud.Catalog
/-! 62a:2–3. The flags mark a kind of crow and a place where people eat it. People of Kefar Tamarta ate the starling, yet he still forbids it. The starling in one reading and the white swallow in the other, one each. -/
namespace Talmud.CrowKindsDespiteLocalPractice
open Catalog

def paragraph2 : List String := ["עורב", "ותו", "לא", "והתניא", "עורב", "זה", "עורב", "למינו", "ר'", "אליעזר", "אומר", "להביא", "את", "הזרזיר", "אמרו", "לו", "לר'", "אליעזר", "והלא", "אנשי", "כפר", "תמרתא", "שביהודה", "היו", "אוכלים", "אותן", "מפני", "שיש", "להן", "זפק", "אמר", "להם", "אף", "הן", "עתידין", "ליתן", "את", "הדין"]
def paragraph3 : List String := ["דבר", "אחר", "למינהו", "להביא", "סנונית", "לבנה", "דברי", "ר\"א", "אמרו", "לו", "והלא", "אנשי", "גליל", "העליון", "אוכלים", "אותו", "מפני", "שקרקבנו", "נקלף", "אמר", "להם", "אף", "הן", "עתידין", "ליתן", "את", "הדין", "אלא", "עורב", "וכל", "מין", "עורב"]

def words : List String := paragraph2 ++ paragraph3
abbrev eliezerForbids (crowKind locallyEaten : Bool) := crowKind
abbrev addedKinds (starling whiteSwallow : Nat) : Nat := starling + whiteSwallow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 3 = ["ר'", "אליעזר", "אומר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 6 = ["ר'", "אליעזר", "אומר", "להביא", "את", "הזרזיר"] ∧
     (words.drop 32).take 6 = ["אף", "הן", "עתידין", "ליתן", "את", "הדין"]) ∧
    (eliezerForbids true e = true ∧ eliezerForbids false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s w : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 38).take 6 = ["דבר", "אחר", "למינהו", "להביא", "סנונית", "לבנה"]) ∧
    (s = 1 → w = 1 → addedKinds s w = 2) := by
  refine ⟨by decide, ?_⟩
  unfold addedKinds
  omega

end Talmud.CrowKindsDespiteLocalPractice
