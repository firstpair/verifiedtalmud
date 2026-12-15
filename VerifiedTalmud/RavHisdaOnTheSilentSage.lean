import VerifiedTalmud.Catalog
/-! 64b:14. The first flag says the matter is rabbinic, the second that the Sages instituted it. All that the Sages instituted, they instituted like Torah law. The silent Sage, Rav Ḥinnana of Vardonia, has no catalog entry. The function gives who reports that the Sage fell silent: Rav Ḥisda. -/
namespace Talmud.RavHisdaOnTheSilentSage
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "אישתיק", "וורדאן", "מאי", "הוה", "ליה", "למימר", "כל", "דתקון", "רבנן"]

abbrev likeTorah (rabbinic instituted : Bool) : Bool := rabbinic && instituted
abbrev noticedSilence (silent : Bool) : Option Person := if silent then some «rav-chisda» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 9).take 3 = ["כל", "דתקון", "רבנן"]) ∧
    (likeTorah r true = r ∧ likeTorah r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 4 = ["אמר", "רב", "חסדא", "אישתיק"]) ∧
    (noticedSilence true = some «rav-chisda» ∧ noticedSilence false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavHisdaOnTheSilentSage
