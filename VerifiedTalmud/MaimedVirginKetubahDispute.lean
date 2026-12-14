import VerifiedTalmud.Catalog
/-! 11a:15–16. Rabbi Meir gives her two hundred dinars like any virgin; the Sages give her a maneh, one hundred. A woman who is no longer a virgin after marriage receives a maneh whatever view is taken of the injured woman. -/
namespace Talmud.MaimedVirginKetubahDispute
open Catalog

def paragraph15 : List String := ["מתני׳", "הגדול", "שבא", "על", "הקטנה", "וקטן", "שבא", "על", "הגדולה", "ומוכת", "עץ", "כתובתן", "מאתים", "דברי", "רבי", "מאיר", "וחכ\"א", "מוכת", "עץ", "כתובתה", "מנה"]
def paragraph16 : List String := ["בתולה", "אלמנה", "גרושה", "וחלוצה", "מן", "הנישואין", "כתובתן", "מנה"]

def words : List String := paragraph15 ++ paragraph16
abbrev ketubahOf (virgin maimed meirView : Bool) : Nat := if !virgin then 100 else if maimed && !meirView then 100 else 200

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 13).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 4 = ["מוכת", "עץ", "כתובתה", "מנה"]) ∧
    (ketubahOf true true true = 200 ∧ ketubahOf true true false = 100 ∧ ketubahOf true false false = 200) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m v : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 21).take 8 = ["בתולה", "אלמנה", "גרושה", "וחלוצה", "מן", "הנישואין", "כתובתן", "מנה"]) ∧
    (ketubahOf false m v = 100) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases v <;> decide

end Talmud.MaimedVirginKetubahDispute
