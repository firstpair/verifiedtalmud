import VerifiedTalmud.Catalog
/-! 45b:20–21. The first flag marks following Rabbi Natan, the second a dough checked within an hour of being put there. Rava rules like Rabbi Natan, so it is spoiled at once. The first flag marks an owner who is particular about the dough, the second one who wants it to stay. Dough he minds interposes; dough he wants kept counts as the bowl. -/
namespace Talmud.SpoiledEvenWithinAnHour
open Catalog

def paragraph20 : List String := ["אמר", "רבא", "הלכה", "כר'", "נתן", "אפילו", "יום", "אחד", "ואפילו", "שעה", "אחת:"]
def paragraph21 : List String := ["וכן", "לענין", "טומאה", "אם", "מקפיד", "עליו", "חוצץ", "ואם", "רוצה", "בקיומו", "הרי", "הוא", "כעריבה:"]

def words : List String := paragraph20 ++ paragraph21
abbrev spoiled (followsNatan withinHour : Bool) : Bool := followsNatan || !withinHour
abbrev interposes (particular wantsIt : Bool) : Bool := particular && !wantsIt

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 4).take 1 = ["נתן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 5).take 6 = ["אפילו", "יום", "אחד", "ואפילו", "שעה", "אחת:"]) ∧
    (spoiled true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 14).take 10 = ["אם", "מקפיד", "עליו", "חוצץ", "ואם", "רוצה", "בקיומו", "הרי", "הוא", "כעריבה:"]) ∧
    (interposes p true = false ∧ interposes true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SpoiledEvenWithinAnHour
