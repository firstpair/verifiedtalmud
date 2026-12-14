import VerifiedTalmud.Catalog
/-! 56b:12. The flags mark serving idolatry as a menial and having “he did evil” written of him. Even menial service would have been preferable to that verse. The flags mark his own evil and his failure to stop his wives. The verse is read as blame for not protesting, not for idolatry he committed himself. -/
namespace Talmud.BetterAServantThanDidEvil
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "נוח", "לו", "לאותו", "צדיק", "שיהא", "שמש", "לדבר", "אחר", "ואל", "יכתב", "בו", "ויעש", "הרע", "בעיני", "ה'"]

abbrev preferable (servantToIdolatry writtenEvil : Bool) := servantToIdolatry || !writtenEvil
abbrev blamed (didEvil failedToProtest : Bool) := didEvil || failedToProtest

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 8 = ["נוח", "לו", "לאותו", "צדיק", "שיהא", "שמש", "לדבר", "אחר"]) ∧
    (preferable true w = true ∧ preferable false true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 5 = ["ואל", "יכתב", "בו", "ויעש", "הרע"]) ∧
    (blamed false true = true ∧ blamed d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BetterAServantThanDidEvil
