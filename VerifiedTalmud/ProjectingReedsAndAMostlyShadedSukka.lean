import VerifiedTalmud.Catalog
/-! 19a:11–12. Reeds projecting in front of the sukka with one wall running along them count even without their own fitness. Flags: a wall extends; the part has its own fitness. The case is a sukka mostly shaded with a small part sunnier than shaded; it is valid. -/
namespace Talmud.ProjectingReedsAndAMostlyShadedSukka
open Catalog

def paragraph11 : List String := ["רבה", "ורב", "יוסף", "אמרי", "תרווייהו", "הכא", "בקנים", "היוצאים", "לפנים", "מן", "הסוכה", "ומשכא", "ואזלא", "חדא", "דופן", "בהדייהו", "מהו", "דתימא", "הא", "לית", "בה", "הכשר", "סוכה", "קמ\"ל"]
def paragraph12 : List String := ["רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "לא", "נצרכה", "אלא", "לסוכה", "שרובה", "צלתה", "מרובה", "מחמתה", "ומעוטה", "חמתה", "מרובה", "מצלתה", "מהו", "דתימא", "תפסל", "בהך", "פורתא", "קא", "משמע", "לן", "ומאי", "יוצא", "יוצא", "מהכשר", "סוכה"]

def words : List String := paragraph11 ++ paragraph12
abbrev projectingCounts (wallExtends ownFitness : Bool) := wallExtends
abbrev validSukka (mostlyShaded smallPartSunny : Bool) := mostlyShaded

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["ורב", "יוסף"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 24).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 6 = ["הכא", "בקנים", "היוצאים", "לפנים", "מן", "הסוכה"]) ∧
    (projectingCounts true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 8 = ["לא", "נצרכה", "אלא", "לסוכה", "שרובה", "צלתה", "מרובה", "מחמתה"]) ∧
    (validSukka true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ProjectingReedsAndAMostlyShadedSukka
