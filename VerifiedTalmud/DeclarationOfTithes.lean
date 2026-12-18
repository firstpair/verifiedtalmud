import VerifiedTalmud.Catalog
/-! 7:1:4. The flag says whether it is the declaration of tithes. “You shall declare and say”. -/
namespace Talmud.DeclarationOfTithes
open Catalog

def words : List String := ["וִידּוּי", "מַעֲשֵׂר.", "דִּכְתִּיב", "וְעָנִיתָ", "וְאָמַרְתָּ."]

abbrev hebrew2601 (declaration : Bool) : Bool := declaration

theorem textualCase  :
    ((words.drop 0).take 2 = ["וִידּוּי", "מַעֲשֵׂר."]) ∧
    (hebrew2601 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["דִּכְתִּיב", "וְעָנִיתָ", "וְאָמַרְתָּ."]) ∧
    (hebrew2601 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeclarationOfTithes
