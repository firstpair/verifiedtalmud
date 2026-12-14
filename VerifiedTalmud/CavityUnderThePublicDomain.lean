import VerifiedTalmud.Catalog
/-! 60a:9–10. The flags mark Rabbi Eliezer’s view and that the roof bears a wagon loaded with stones. ר"א is read as Rabbi Eliezer, the Tanna of Mishna Bava Batra 3:8, as the English has it. The flags mark that the cover weakens and that the owner does not notice. The Rabbis fear a weakening he will not be aware of. -/
namespace Talmud.CavityUnderThePublicDomain
open Catalog

def paragraph9 : List String := ["מתני׳", "אין", "עושין", "חלל", "תחת", "רה\"ר", "בורות", "שיחין", "ומערות", "ר\"א", "מתיר", "כדי", "שתהא", "עגלה", "מהלכת", "וטעונה", "אבנים", "אין", "מוציאין", "זיזין", "וגזוזטראות", "לרה\"ר", "אלא", "אם", "רצה", "כונס", "לתוך", "שלו", "ומוציא", "לקח", "חצר", "ובה", "זיזין", "וגזוזטראות", "הרי", "זו", "בחזקתה:"]
def paragraph10 : List String := ["גמ׳", "ורבנן", "זימנין", "דמפחית", "ולאו", "אדעתיה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayDig (eliezerView bearsLoadedWagon : Bool) : Bool := eliezerView && bearsLoadedWagon
abbrev rabbisFear (weakens unnoticed : Bool) : Bool := weakens && unnoticed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 3 = ["ר\"א", "מתיר", "כדי"]) else
  false

theorem textualCase (e w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 8 = ["ר\"א", "מתיר", "כדי", "שתהא", "עגלה", "מהלכת", "וטעונה", "אבנים"]) ∧
    (mayDig true true = true ∧ mayDig false w = false ∧ mayDig e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 39).take 3 = ["זימנין", "דמפחית", "ולאו"]) ∧
    (rabbisFear true true = true ∧ rabbisFear w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CavityUnderThePublicDomain
