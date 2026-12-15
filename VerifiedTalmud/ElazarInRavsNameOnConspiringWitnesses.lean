import VerifiedTalmud.Catalog
/-! 75b:21–22. The flags mark that the testimony can be refuted as conspiratory and that it merely supports an admission. Unrefutable testimony stands only as support. The flags mark conspiring witnesses and the thief’s admission. Rabbi Elazar (the Amora ben Pedat) answers in Rav’s name for the case the baraita sets. -/
namespace Talmud.ElazarInRavsNameOnConspiringWitnesses
open Catalog

def paragraph21 : List String := ["והא", "קיימא", "לן", "דעדות", "שאי", "אתה", "יכול", "להזימה", "לא", "הויא", "עדות", "הני", "מילי", "היכא", "דלא", "ידעי", "באיזה", "יום", "באיזה", "שעה", "דליכא", "לעדות", "כלל", "אבל", "הכא", "סיועי", "הוא", "דקא", "מסייעי", "ליה"]
def paragraph22 : List String := ["אמר", "מר", "הן", "משלמין", "תשלומי", "כפל", "מדקא", "מודה", "דגנב", "קרן", "בעי", "שלומי", "אמר", "רבי", "אלעזר", "משמיה", "דרב", "תני"]

def words : List String := paragraph21 ++ paragraph22
abbrev validTestimony (refutable supporting : Bool) : Bool := refutable || supporting
abbrev witnessesPay (conspiring thiefAdmitted : Bool) : Bool := conspiring && thiefAdmitted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 44).take 1 = ["אלעזר"]) else
  if p = «rav» then decide ((words.drop 46).take 1 = ["דרב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 8 = ["דעדות", "שאי", "אתה", "יכול", "להזימה", "לא", "הויא", "עדות"]) ∧
    (validTestimony false s = true → s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 32).take 4 = ["הן", "משלמין", "תשלומי", "כפל"]) ∧
    (witnessesPay c t = true → c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

end Talmud.ElazarInRavsNameOnConspiringWitnesses
