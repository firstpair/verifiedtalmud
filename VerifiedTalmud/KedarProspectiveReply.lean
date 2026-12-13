import VerifiedTalmud.Catalog
/-! 24a:15. Rabbi Eliezer answers the objection from Kedar’s flocks by placing the verse in the future and treating the people as converts then. In this reconstruction a change of status affects the objection only under the future reading. -/
namespace Talmud.KedarProspectiveReply
open Catalog

def words : List String := ["פתח", "אידך", "מינייהו", "ואמר", "מאי", "אותיבו", "ליה", "חברוהי", "לר\"א", "(ישעיהו", "ס,", "ז)", "כל", "צאן", "קדר", "יקבצו", "לך", "וגו'", "אמר", "להן", "ר\"א", "כולם", "גרים", "גרורים", "הם", "לעתיד", "לבא"]

def objection (future converts : Bool) := !(future && converts)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 1 = ["לר\"א"]) else
  false

theorem textualCase (f c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 5 = ["כל", "צאן", "קדר", "יקבצו", "לך"] ∧
     (words.drop 21).take 6 = ["כולם", "גרים", "גרורים", "הם", "לעתיד", "לבא"]) ∧
    (objection f c = false ↔ f = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 21).take 6 = ["כולם", "גרים", "גרורים", "הם", "לעתיד", "לבא"]) ∧
    (objection f false ≠ objection f true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.KedarProspectiveReply
