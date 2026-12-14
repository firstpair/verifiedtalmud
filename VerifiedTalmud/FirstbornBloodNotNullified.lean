import VerifiedTalmud.Catalog
/-! 81a:8–10. The flags mark firstborn blood and that it is not nullified by the other blood. Then the mixture is offered. The flags mark that the blood was mixed and that it is the blood of a burnt offering. It keeps its name and is sprinkled as such even after mixing. -/
namespace Talmud.FirstbornBloodNotNullified
open Catalog

def paragraph8 : List String := ["מתיב", "רב", "הונא", "בר", "יהודה", "קדש", "הם", "שאם", "נתערב", "בדם", "קדשים", "אחרים", "יקרבו", "מאי", "לאו", "סוף", "עולה", "ובכור", "וש\"מ", "מקום", "עולה", "מקום", "שירים", "לא", "תחילת", "עולה", "ובכור"]
def paragraph9 : List String := ["ומאי", "קא", "משמע", "לן", "דאין", "עולין", "מבטלים", "זה", "את", "זה", "האי", "(ויקרא", "טז,", "יד)", "מולקח", "מדם", "הפר", "ומדם", "השעיר", "נפקא", "תנאי", "היא", "איכא", "דנפקא", "ליה", "מהכא", "ואיכא", "דנפקא", "ליה", "מהכא"]
def paragraph10 : List String := ["מתיב", "רבא", "(ויקרא", "א,", "ה)", "והקריבו", "בני", "אהרן", "את", "הדם", "וזרקו", "את", "הדם", "מה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev offeredAfterMixing (firstbornBlood notNullified : Bool) : Bool := firstbornBlood && notNullified
abbrev sprinkledAsItsOwn (mixed burntOfferingBlood : Bool) : Bool := burntOfferingBlood

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 0).take 5 = ["מתיב", "רב", "הונא", "בר", "יהודה"]) else
  if p = «rava» then decide ((words.drop 57).take 2 = ["מתיב", "רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 6 = ["שאם", "נתערב", "בדם", "קדשים", "אחרים", "יקרבו"]) ∧
    (offeredAfterMixing true true = true ∧ offeredAfterMixing f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 62).take 8 = ["והקריבו", "בני", "אהרן", "את", "הדם", "וזרקו", "את", "הדם"]) ∧
    (sprinkledAsItsOwn true true = true ∧ sprinkledAsItsOwn m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FirstbornBloodNotNullified
