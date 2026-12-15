import VerifiedTalmud.Catalog
/-! 94a:8–9. A courtyard breached into the public domain is a public domain for Rabbi Eliezer, so carrying between it and a private domain (domain 0) is liable. The flag marks his view; domain 1 is the public domain. The Rabbis treat it as a karmelit: carrying between it and the public domain is exempt, and so is any carrying from it. -/
namespace Talmud.BreachedCourtyardAsKarmelit
open Catalog

def paragraph8 : List String := ["מתני׳", "חצר", "שנפרצה", "לרשות", "הרבים", "המכניס", "מתוכה", "לרה\"י", "או", "מרה\"י", "לתוכה", "חייב", "דברי", "רבי", "אליעזר"]
def paragraph9 : List String := ["וחכמים", "אומרים", "מתוכה", "לרשות", "הרבים", "או", "מרשות", "הרבים", "לתוכה", "פטור", "מפני", "שהיא", "ככרמלית:"]

def words : List String := paragraph8 ++ paragraph9
abbrev liable (eliezerView : Bool) (otherDomain : Nat) : Bool := eliezerView && decide (otherDomain = 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 3 = ["דברי", "רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 4 = ["חייב", "דברי", "רבי", "אליעזר"]) ∧
    (liable true 0 = true ∧ liable true 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 24).take 3 = ["פטור", "מפני", "שהיא"]) ∧
    (liable false 1 = false ∧ liable false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreachedCourtyardAsKarmelit
