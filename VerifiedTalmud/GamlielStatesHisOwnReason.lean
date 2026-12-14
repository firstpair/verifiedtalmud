import VerifiedTalmud.Catalog
/-! 13a:2–5. The flags record whether one may eat leaven and whether one may feed it to an animal. The mishna ties feeding to eating, which leaves no hour in which eating is forbidden but feeding allowed, as Rabbi Yehuda’s fifth hour would be. Authority 0 is Rabbi Meir (eat through the fifth hour), 1 Rabbi Yehuda (through the fourth), 2 Rabban Gamliel. The flag marks teruma. Rabban Gamliel matches Rabbi Yehuda for ordinary food and Rabbi Meir for teruma, a reason of his own, so Rav Naḥman says he does not decide between them. -/
namespace Talmud.GamlielStatesHisOwnReason
open Catalog

def paragraph2 : List String := ["אמר", "רב", "נחמן", "אמר", "רב", "הלכה", "כרבי", "יהודה", "אמר", "ליה", "רבא", "לרב", "נחמן", "ונימא", "מר", "הלכה", "כר'", "מאיר", "דסתם", "לן", "תנא", "כוותיה"]
def paragraph3 : List String := ["דתנן", "כל", "שעה", "שמותר", "לאכול", "מאכיל"]
def paragraph4 : List String := ["ההיא", "לאו", "סתמא", "הוא", "משום", "דקשיא", "מותר"]
def paragraph5 : List String := ["ונימא", "מר", "הלכה", "כרבן", "גמליאל", "דהוה", "ליה", "מכריע", "א\"ל", "רבן", "גמליאל", "לאו", "מכריע", "הוא", "טעם", "דנפשיה", "קאמר"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev unattributed (mayEat mayFeed : Bool) : Bool := mayEat == mayFeed
abbrev lastHour (authority : Nat) (teruma : Bool) : Nat := if authority = 0 then 5 else if authority = 1 then 4 else (if teruma then 5 else 4)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 5 = ["אמר", "רב", "נחמן", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 2).take 4 = ["נחמן", "אמר", "רב", "הלכה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["כרבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 17).take 2 = ["מאיר", "דסתם"]) else
  if p = «rava» then decide ((words.drop 8).take 5 = ["אמר", "ליה", "רבא", "לרב", "נחמן"]) else
  if p = «rabban-gamliel» then decide ((words.drop 44).take 4 = ["רבן", "גמליאל", "לאו", "מכריע"]) else
  false

theorem textualCase (e f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 23).take 5 = ["כל", "שעה", "שמותר", "לאכול", "מאכיל"]) ∧
    (unattributed false true = false ∧ (unattributed e f = true → e = false → f = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 49).take 3 = ["טעם", "דנפשיה", "קאמר"]) ∧
    (lastHour 2 t = (if t then lastHour 0 t else lastHour 1 t) ∧ lastHour 2 false ≠ lastHour 2 true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.GamlielStatesHisOwnReason
