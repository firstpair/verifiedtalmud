import VerifiedTalmud.Catalog
/-! 26b:27–28. The first flag marks the transgression and the second the belief that the act was a commandment. They believed they were performing a commandment. -/
namespace Talmud.GravediggersOnTheFestival
open Catalog

def paragraph27 : List String := ["הנהו", "קבוראי", "דקבור", "נפשא", "ביום", "טוב", "ראשון", "של", "עצרת", "שמתינהו", "רב", "פפא", "ופסלינהו", "לעדות", "ואכשרינהו", "רב", "הונא", "בריה", "דרב", "יהושע"]
def paragraph28 : List String := ["אמר", "ליה", "רב", "פפא", "והא", "רשעים", "נינהו", "סברי", "מצוה", "קא", "עבדי"]

def words : List String := paragraph27 ++ paragraph28
abbrev disqualified (transgressed thoughtMitzva : Bool) := transgressed && !thoughtMitzva

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 10).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 15).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (t m : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 12).take 3 = ["ופסלינהו", "לעדות", "ואכשרינהו"]) ∧
    (disqualified t m = true ↔ t = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 27).take 4 = ["סברי", "מצוה", "קא", "עבדי"]) ∧
    (disqualified t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.GravediggersOnTheFestival
