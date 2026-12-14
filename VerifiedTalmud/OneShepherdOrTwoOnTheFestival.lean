import VerifiedTalmud.Catalog
/-! 37b:2–4. The first flag says the town has only one shepherd, so the owner knows to whom he will give the animal, the second that Rabbi Dosa’s view is followed. In a town with two shepherds the animal remains bound to its owner’s limits. Rabba bar bar Ḥana reports that Rabbi Yoḥanan rules like Rabbi Dosa; this fits the unattributed mishna because Rabbi Dosa speaks of a town with one shepherd. Rabbi Dosa here is taken to be the Tanna of the catalog entry rabbi-dosa. -/
namespace Talmud.OneShepherdOrTwoOnTheFestival
open Catalog

def paragraph2 : List String := ["אפי'", "תימא", "ר'", "דוסא", "ולא", "קשיא", "כאן", "ברועה", "אחד", "כאן", "בשני", "רועים", "דיקא", "נמי", "דקתני", "לבנו", "או", "לרועה", "שמע", "מינה"]
def paragraph3 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "הלכה", "כר'", "דוסא", "ומי", "אמר", "ר'", "יוחנן", "הכי", "והאמר", "ר'", "יוחנן", "הלכה", "כסתם", "משנה", "ותנן", "הבהמה", "והכלים", "כרגלי", "הבעלים"]
def paragraph4 : List String := ["ולאו", "אוקימנא", "כאן", "ברועה", "אחד", "כאן", "בשני", "רועים"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev followsShepherd (oneShepherd dosaView : Bool) : Bool := oneShepherd && dosaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 0).take 4 = ["אפי'", "תימא", "ר'", "דוסא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 20).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 5 = ["ומי", "אמר", "ר'", "יוחנן", "הכי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 6 = ["כאן", "ברועה", "אחד", "כאן", "בשני", "רועים"]) ∧
    (followsShepherd false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-dosa» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 3 = ["הלכה", "כר'", "דוסא"]) ∧
    (followsShepherd true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneShepherdOrTwoOnTheFestival
