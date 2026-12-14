import VerifiedTalmud.Catalog
/-! 141b:10–11. He flogged him and told him to let the wings grow back and send it away again. The first flag selects the tanna Rabbi Yehuda’s view, the second says the flogging is rabbinic. On the tanna Rabbi Yehuda’s view one is flogged and need not send; on the Rabbis’ view one sends and is not flogged. Rav Yehuda followed the Rabbis and added rabbinic lashes for rebelliousness. -/
namespace Talmud.ClippedWingThenCaught
open Catalog

def paragraph10 : List String := ["ההוא", "דגזינהו", "לגפה", "ושלחה", "ואח\"כ", "תפשה", "נגדיה", "רב", "יהודה", "א\"ל", "זיל", "רבי", "לה", "גדפיה", "ושלחה"]
def paragraph11 : List String := ["כמאן", "אי", "כר'", "יהודה", "לוקה", "ואין", "משלח", "אי", "כרבנן", "משלח", "ואין", "לוקה", "לעולם", "כרבנן", "ומכת", "מרדות", "מדרבנן"]

def words : List String := paragraph10 ++ paragraph11
abbrev torahFlogging (tannaYehuda : Bool) : Bool := tannaYehuda
abbrev mustSend (tannaYehuda : Bool) : Bool := !tannaYehuda
abbrev flogged (tannaYehuda rabbinicLashes : Bool) : Bool := tannaYehuda || rabbinicLashes

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 3 = ["נגדיה", "רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 10).take 5 = ["זיל", "רבי", "לה", "גדפיה", "ושלחה"]) ∧
    (flogged false true = true ∧ mustSend false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 27).take 5 = ["לעולם", "כרבנן", "ומכת", "מרדות", "מדרבנן"]) ∧
    (torahFlogging true = true ∧ mustSend true = false ∧ flogged false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClippedWingThenCaught
