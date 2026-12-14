import VerifiedTalmud.Catalog
/-! 19b:5–6. To the Rabbis, who hold that the first acquisition is like a betrothal taking effect retroactively when the master designates her; Rabbi Yosei son of Rabbi Yehuda does not. The flags are the Rabbis’ view and that the master said “from now”. Rav Aḥa son of Rava (בריה דרבא) is taken as the catalog’s Rav Aḥa bar Rava. Lest one think that the Rabbis count her betrothed even when the master did not say “from now”: like the man in the parable, he must have said it. -/
namespace Talmud.MasterWhoSaidFromNow
open Catalog

def paragraph5 : List String := ["אמר", "רב", "אחא", "בריה", "דרבא", "משל", "לרבנן", "פשיטא"]
def paragraph6 : List String := ["מהו", "דתימא", "הא", "לא", "אמר", "ליה", "מעכשיו", "קמ\"ל"]

def words : List String := paragraph5 ++ paragraph6
abbrev betrothedToMaster (rabbisView saidFromNow : Bool) : Bool := rabbisView && saidFromNow

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 0).take 5 = ["אמר", "רב", "אחא", "בריה", "דרבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     (words.drop 5).take 3 = ["משל", "לרבנן", "פשיטא"]) ∧
    (betrothedToMaster true true = true ∧ betrothedToMaster false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-aha-b-rava» = true ∧
     (words.drop 10).take 5 = ["הא", "לא", "אמר", "ליה", "מעכשיו"]) ∧
    (betrothedToMaster true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MasterWhoSaidFromNow
