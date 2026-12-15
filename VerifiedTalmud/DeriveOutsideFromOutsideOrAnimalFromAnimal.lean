import VerifiedTalmud.Catalog
/-! 83a:6–9. View 0 derives outside from outside, view 1 an animal from an animal; the flags mark which kind of source is offered. The second view accepts only an animal source, never a rule about a person. View 2 is Rabbi Yehuda; the flag marks that the priest took it in intentionally. Taken in unwittingly it stays fit, and intentionally it is unfit; Rabbi Yirmeya then brings a proof on whether atonement is needed for that. -/
namespace Talmud.DeriveOutsideFromOutsideOrAnimalFromAnimal
open Catalog

def paragraph6 : List String := ["במאי", "קמיפלגי", "מ\"ס", "דנין", "חוץ", "מחוץ", "ואין", "דנין", "חוץ", "מבפנים"]
def paragraph7 : List String := ["ומ\"ס", "דנין", "בהמה", "מבהמה", "ואין", "דנין", "בהמה", "מאדם:"]
def paragraph8 : List String := ["רבי", "יהודה", "אומר", "כו':", "הא", "מזיד", "פסול", "בשכיפר", "או", "בשלא", "כיפר"]
def paragraph9 : List String := ["אמר", "רבי", "ירמיה", "ממשמע", "שנאמר", "ואת", "פר", "החטאת", "ואת", "שעיר", "החטאת", "אשר", "הובא", "את", "דמם", "(אל", "אהל", "מועד)", "לכפר", "בקודש", "מה", "ת\"ל", "(ויקרא", "טז,", "כח)", "והשורף"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev derives (view : Nat) (outsideSource animalSource : Bool) : Bool := if view = 0 then outsideSource else animalSource
abbrev fitAfterEntry (view : Nat) (intentional : Bool) : Bool := if view = 2 then !intentional else false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 30).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase (o a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 11).take 6 = ["דנין", "בהמה", "מבהמה", "ואין", "דנין", "בהמה"]) ∧
    (derives 1 o a = a) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 22).take 3 = ["הא", "מזיד", "פסול"]) ∧
    (fitAfterEntry 2 i = !i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.DeriveOutsideFromOutsideOrAnimalFromAnimal
