import VerifiedTalmud.Catalog
/-! 39b:19–20. The first flag marks drawing the lots and the second treating the lots as indispensable. The baraita calls the lots a mitzva yet validates a designation without them. On the first version everyone agrees that for Rabbi Yehuda the lots are not indispensable, so the baraita is his. Rabbi Yehuda is the Tanna Rabbi Yehuda bar Ilai. -/
namespace Talmud.LotsNotIndispensable
open Catalog

def paragraph19 : List String := ["מיתיבי", "מצוה", "להגריל", "ואם", "לא", "הגריל", "כשר"]
def paragraph20 : List String := ["בשלמא", "להך", "לישנא", "דאמרת", "אליבא", "דרבי", "יהודה", "כולי", "עלמא", "לא", "פליגי", "דלא", "מעכבא", "הא", "מני", "רבי", "יהודה", "היא"]

def words : List String := paragraph19 ++ paragraph20
abbrev validDesignation (drewLots lotsIndispensable : Bool) := drewLots || !lotsIndispensable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 3 = ["רבי", "יהודה", "היא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 6 = ["מצוה", "להגריל", "ואם", "לא", "הגריל", "כשר"]) ∧
    (validDesignation false false = true ∧ validDesignation true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 5 = ["הא", "מני", "רבי", "יהודה", "היא"]) ∧
    (validDesignation d false = true ∧ validDesignation false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LotsNotIndispensable
