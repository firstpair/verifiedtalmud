import VerifiedTalmud.Catalog
/-! 50a:10–12. The first flag selects Rabbi Yoḥanan’s reading; the other two say whether the item is a bell hung between a horse’s eyes or spoil taken by Israel. On Rabbi Elazar’s reading only the bells are meant. On Rabbi Yoḥanan’s reading the verse speaks of all the spoil Israel takes until the horse runs and casts its shadow; whether the item is a bell does not matter. -/
namespace Talmud.BellsAndSpoilsHolyToTheLord
open Catalog

def paragraph10 : List String := ["א\"ר", "יהושע", "בן", "לוי", "עתיד", "הקב\"ה", "להוסיף", "על", "ירושלים", "עד", "שהסוס", "רץ", "ומציל"]
def paragraph11 : List String := ["ר'", "אלעזר", "אמר", "כל", "מצילות", "שתולין", "לסוס", "בין", "עיניו", "יהיה", "קדש", "לה'"]
def paragraph12 : List String := ["ור'", "יוחנן", "אמר", "כל", "ביזה", "שבוזזין", "ישראל", "עד", "שעה", "שהסוס", "רץ", "ומציל", "יהיה", "קדש", "לה'"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev holyToTheLord (yochananView isBell isSpoil : Bool) : Bool := if yochananView then isSpoil else isBell

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 0).take 4 = ["א\"ר", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 13).take 3 = ["ר'", "אלעזר", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 3 = ["ור'", "יוחנן", "אמר"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 9 = ["כל", "מצילות", "שתולין", "לסוס", "בין", "עיניו", "יהיה", "קדש", "לה'"]) ∧
    (holyToTheLord false b s = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (b s : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 12 = ["כל", "ביזה", "שבוזזין", "ישראל", "עד", "שעה", "שהסוס", "רץ", "ומציל", "יהיה", "קדש", "לה'"]) ∧
    (holyToTheLord true b s = s) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.BellsAndSpoilsHolyToTheLord
