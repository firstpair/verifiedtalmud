import VerifiedTalmud.Catalog
/-! 109b:5–6. The Sodom judge made the wounded man pay his assailant a bloodletting fee; Eliezer wounded the judge and told him to pay the assailant the fee now owed to Eliezer. With equal fees nothing is left for Eliezer to pay. The first flag marks a guest invited to lie on the bed, the second Eliezer’s claim of a vow not to sleep on a bed since his mother died. With the vow he did not lie on it. -/
namespace Talmud.EliezerInSodom
open Catalog

def paragraph5 : List String := ["אליעזר", "עבד", "אברהם", "איתרמי", "התם", "פדיוהי", "אתא", "לקמיה", "דיינא", "א\"ל", "הב", "ליה", "אגרא", "דשקל", "לך", "דמא", "שקל", "גללא", "פדיוהי", "איהו", "לדיינא", "אמר", "מאי", "האי", "א\"ל", "אגרא", "דנפק", "לי", "מינך", "הב", "ניהליה", "להאי", "וזוזי", "דידי", "כדקיימי", "קיימי"]
def paragraph6 : List String := ["הויא", "להו", "פורייתא", "דהוו", "מגני", "עלה", "אורחין", "כי", "מאריך", "גייזי", "ליה", "כי", "גוץ", "מתחין", "ליה", "אליעזר", "עבד", "אברהם", "אקלע", "להתם", "אמרו", "ליה", "קום", "גני", "אפוריא", "אמר", "להון", "נדרא", "נדרי", "מן", "יומא", "דמיתת", "אמא", "לא", "גנינא", "אפוריא"]

def words : List String := paragraph5 ++ paragraph6
abbrev eliezerOwes (feeToAssailant feeFromJudge : Nat) : Nat := feeToAssailant - feeFromJudge
abbrev liesOnBed (invited vowed : Bool) := invited && !vowed

def inPassage (p : Person) : Bool :=
  if p = «eliezer» then decide ((words.drop 0).take 4 = ["אליעזר", "עבד", "אברהם", "איתרמי"]) else
  if p = «abraham» then decide ((words.drop 1).take 3 = ["עבד", "אברהם", "איתרמי"]) else
  false

theorem textualCase (f : Nat) :
    (inPassage «eliezer» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 25).take 7 = ["אגרא", "דנפק", "לי", "מינך", "הב", "ניהליה", "להאי"]) ∧
    (eliezerOwes f f = 0) := by
  refine ⟨by decide, ?_⟩
  unfold eliezerOwes
  omega

theorem consequence (i : Bool) :
    (inPassage «eliezer» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 63).take 8 = ["נדרא", "נדרי", "מן", "יומא", "דמיתת", "אמא", "לא", "גנינא"]) ∧
    (liesOnBed true true = false ∧ liesOnBed i false = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.EliezerInSodom
