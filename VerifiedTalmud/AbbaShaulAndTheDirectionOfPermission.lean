import VerifiedTalmud.Catalog
/-! 150b:13. Apply Abba Shaul’s positive rule by contraposition to hiring workers or bringing produce, assuming the first clause is the referent under discussion. The continuation on 151a considers starting with a ban on speech. A case where speech is barred but waiting allowed separates that formulation from the original. -/
namespace Talmud.AbbaShaulAndTheDirectionOfPermission
open Catalog

def words : List String := ["כלל", "אמר", "אבא", "שאול", "כל", "שאני", "וכו':", "(איבעיא", "להו)", "אבא", "שאול", "אהייא", "אילימא", "ארישא", "קאי", "אין", "מחשיכין", "על", "התחום", "לשכור", "פועלים", "להביא", "פירות"]

abbrev rule265 (speak waitOK : Bool) := speak = true → waitOK = true
abbrev negative265 (speak waitOK : Bool) := speak = false → waitOK = false

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 2).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 0).take 4 = ["כלל", "אמר", "אבא", "שאול"] ∧
     (words.drop 15).take 8 = ["אין", "מחשיכין", "על", "התחום", "לשכור", "פועלים", "להביא", "פירות"]) ∧
    (rule265 s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 9).take 6 = ["אבא", "שאול", "אהייא", "אילימא", "ארישא", "קאי"]) ∧
    (rule265 false true ∧ ¬ negative265 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbaShaulAndTheDirectionOfPermission
