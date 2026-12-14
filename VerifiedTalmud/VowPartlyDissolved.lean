import VerifiedTalmud.Catalog
/-! 66a:2–4. The flags mark Rabbi Akiva’s teaching and that part of the vow was dissolved. ר"ע is Rabbi Akiva, who taught that a vow dissolved in part is dissolved entirely; before him, only the Festival days were permitted. The numbers are the people named and the one released. Only the last is permitted; all the rest stay forbidden. -/
namespace Talmud.VowPartlyDissolved
open Catalog

def paragraph2 : List String := ["מתני׳", "פותחין", "בימים", "טובים", "ובשבתות", "בראשונה", "היו", "אומרים", "אותן", "הימים", "מותרין", "ושאר", "כל", "הימים", "אסורין", "עד", "שבא", "ר\"ע", "ולימד", "שהנדר", "שהותר", "מכללו", "הותר", "כולו"]
def paragraph3 : List String := ["כיצד", "אמר", "קונם", "שאיני", "נהנה", "לכולכם", "הותר", "אחד", "מהן", "הותרו", "כולן"]
def paragraph4 : List String := ["שאיני", "נהנה", "לזה", "ולזה", "הותר", "הראשון", "הותרו", "כולן", "הותר", "האחרון", "האחרון", "מותר", "וכולן", "אסורין", "(הותר", "האמצעי", "הימנו", "ולמטה", "מותר", "הימנו", "ולמעלה", "אסור)"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev wholeDissolved (akivaTeaching partReleased : Bool) : Bool := akivaTeaching && partReleased
abbrev remainForbidden (people releasedLast : Nat) : Nat := people - releasedLast

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 15).take 4 = ["עד", "שבא", "ר\"ע", "ולימד"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 5 = ["שהנדר", "שהותר", "מכללו", "הותר", "כולו"]) ∧
    (wholeDissolved true true = true ∧ wholeDissolved false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 43).take 6 = ["הותר", "האחרון", "האחרון", "מותר", "וכולן", "אסורין"]) ∧
    (remainForbidden 5 1 = 4 ∧ remainForbidden (n + 1) 1 = n) := by
  refine ⟨by decide, ?_⟩
  unfold remainForbidden
  omega

end Talmud.VowPartlyDissolved
