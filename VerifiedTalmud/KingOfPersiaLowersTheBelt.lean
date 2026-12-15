import VerifiedTalmud.Catalog
/-! 19a:1–2. The flags mark that the belt is at the elbows and that it is raised above them. The belt belongs at the level of the elbows. The flags mark that a king acted for him and that Israel are called a holy nation. Amemar applies “kings shall be your nursing fathers”. Huna bar Natan is identified with the catalog’s Rav Huna b. Rav Natan; King Izgadar has no catalog entry and is unnamed. -/
namespace Talmud.KingOfPersiaLowersTheBelt
open Catalog

def paragraph1 : List String := ["כנגד", "אצילי", "ידיהן"]
def paragraph2 : List String := ["אמר", "רב", "אשי", "אמר", "לי", "הונא", "בר", "נתן", "זימנא", "חדא", "הוה", "קאימנא", "קמיה", "דאיזגדר", "מלכא", "והוה", "מדלי", "לי", "המיינאי", "ותיתייה", "ניהליה", "ואמר", "לי", "(שמות", "יט,", "ו)", "ממלכת", "כהנים", "וגוי", "קדוש", "כתיב", "בכו", "כי", "אתאי", "קמיה", "דאמימר", "א\"ל", "אקיים", "בך", "(ישעיהו", "מט,", "כג)", "והיו", "מלכים", "אומניך:"]

def words : List String := paragraph1 ++ paragraph2
abbrev beltProper (atElbows raised : Bool) : Bool := atElbows && !raised
abbrev kingsServe (kingActed holyNation : Bool) : Bool := kingActed && holyNation

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 4 = ["אמר", "רב", "אשי", "אמר"]) else
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 6).take 5 = ["אמר", "לי", "הונא", "בר", "נתן"]) else
  if p = «amemar» then decide ((words.drop 38).take 1 = ["דאמימר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 0).take 3 = ["כנגד", "אצילי", "ידיהן"]) ∧
    (beltProper true false = true ∧ beltProper e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 29).take 6 = ["ממלכת", "כהנים", "וגוי", "קדוש", "כתיב", "בכו"]) ∧
    (kingsServe true true = true ∧ kingsServe false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.KingOfPersiaLowersTheBelt
