import VerifiedTalmud.CatalogAdditions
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

def attribution4 : List String := ["אילימא", "משל", "לרבי", "יוסי", "ברבי", "יהודה", "הא", "אם", "יש", "שהות", "ביום", "כדי", "לעשות", "עמו", "שוה", "פרוטה", "מקודשת", "ואם", "לאו", "לא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((attribution4.drop 2).take 4 = ["לרבי", "יוסי", "ברבי", "יהודה"]) else
  if p = «rava» then decide ((paragraph5.drop 4).take 1 = ["דרבא"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rava» = true ∧
     participant «rabbi-yose-b-yehudah» = true) ∧
    ((inPassage «rav-aha-b-rava» = true ∧
     (words.drop 5).take 3 = ["משל", "לרבנן", "פשיטא"]) ∧
    (betrothedToMaster true true = true ∧ betrothedToMaster false s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (participant «rava» = true ∧
     participant «rabbi-yose-b-yehudah» = true) ∧
    ((inPassage «rav-aha-b-rava» = true ∧
     (words.drop 10).take 5 = ["הא", "לא", "אמר", "ליה", "מעכשיו"]) ∧
    (betrothedToMaster true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MasterWhoSaidFromNow
