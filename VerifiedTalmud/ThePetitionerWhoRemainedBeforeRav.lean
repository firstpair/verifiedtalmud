import VerifiedTalmud.Catalog
/-! 45a:16. The exchange with Rav and Shimi bar Ḥiyya precedes this sentence. The aligned account identifies the petitioner as the man who stayed and Rav as the one looking. The reported death completes this episode. A second hypothetical encounter with the same gaze and a different outcome is consistent with the single report. -/
namespace Talmud.ThePetitionerWhoRemainedBeforeRav
open Catalog

def words : List String := ["לא", "הוה", "קאזיל", "מקמיה", "יהיב", "ביה", "עיניה", "ושכיב"]

abbrev report941 (depart gaze death : Bool) := !depart && gaze && death

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 3 = ["יהיב", "ביה", "עיניה"]) else
  false

theorem textualCase (d g x : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["לא", "הוה", "קאזיל", "מקמיה"] ∧
     (words.drop 4).take 3 = ["יהיב", "ביה", "עיניה"]) ∧
    (report941 d g x = true → d = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases g <;> cases x <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 4).take 4 = ["יהיב", "ביה", "עיניה", "ושכיב"]) ∧
    (report941 false true true = true ∧ ∃ other : Bool, other = false ∧ report941 false true other = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, false, rfl, by decide⟩

end Talmud.ThePetitionerWhoRemainedBeforeRav
