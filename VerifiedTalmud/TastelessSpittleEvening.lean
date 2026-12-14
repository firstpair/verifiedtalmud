import VerifiedTalmud.Catalog
/-! 63a:2. The flags record eating in the evening and rising early to eat before morning. Rav Pappa’s proposal looks only at the evening. -/
namespace Talmud.TastelessSpittleEvening
open Catalog

def words : List String := ["איזהו", "רוק", "תפל", "תנא", "כל", "שלא", "טעם", "כלום", "מבערב", "סבר", "רב", "פפא", "קמיה", "דרבא", "למימר", "כמאן", "דאמר", "לא", "טעם", "מידי", "באורתא", "אמר", "ליה", "רבא", "מי", "קתני", "בערב", "מבערב", "קתני", "לאפוקי", "היכא", "דקדים", "ואכיל"]

abbrev pappaReading (ateEvening _ateBeforeDawn : Bool) := !ateEvening
abbrev ravaReading (ateEvening ateBeforeDawn : Bool) := !ateEvening && !ateBeforeDawn

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 11).take 1 = ["פפא"]) else
  if p = «rava» then decide ((words.drop 13).take 1 = ["דרבא"]) else
  false

theorem textualCase (e m : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["כל", "שלא", "טעם", "כלום", "מבערב"]) ∧
    (ravaReading e m = true ↔ e = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> decide

theorem consequence (e m : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 9 = ["מי", "קתני", "בערב", "מבערב", "קתני", "לאפוקי", "היכא", "דקדים", "ואכיל"]) ∧
    (pappaReading e m ≠ ravaReading e m ↔ e = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> decide

end Talmud.TastelessSpittleEvening
