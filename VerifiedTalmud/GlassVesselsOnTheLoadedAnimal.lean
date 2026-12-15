import VerifiedTalmud.Catalog
/-! 154b:2–3. Code 1 is taking the vessels by hand, 2 placing cushions under the animal and untying the ropes, 3 untying alone. The first flag marks fragile vessels, the second vessels that may be moved on Shabbat. The mishna rules that vessels that may be moved on Shabbat are simply taken off; Rav Huna therefore speaks of vessels not usable on Shabbat. -/
namespace Talmud.GlassVesselsOnTheLoadedAnimal
open Catalog

def paragraph2 : List String := ["הגיע", "לחצר", "החיצונה:", "אמר", "רב", "הונא", "היתה", "בהמתו", "טעונה", "כלי", "זכוכית", "מביא", "כרים", "וכסתות", "ומניח", "תחתיה", "ומתיר", "החבלים", "והשקין", "נופלים"]
def paragraph3 : List String := ["והאנן", "תנן", "נוטל", "את", "הכלים", "הניטלין", "בשבת"]

def words : List String := paragraph2 ++ paragraph3
abbrev unloadBy (fragile movable : Bool) : Nat := if movable then 1 else if fragile then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 4).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 11).take 5 = ["מביא", "כרים", "וכסתות", "ומניח", "תחתיה"]) ∧
    (unloadBy true false = 2 ∧ unloadBy false false = 3) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 22).take 5 = ["נוטל", "את", "הכלים", "הניטלין", "בשבת"]) ∧
    (unloadBy f true = 1) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.GlassVesselsOnTheLoadedAnimal
