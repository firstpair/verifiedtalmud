import VerifiedTalmud.Catalog
/-! 55b:4–5. The first flag marks that the theft is publicly known, the second that the offering was stolen. The mishna says that a stolen sin-offering not publicly known atones, for the benefit of the altar; this fits Ulla, while for Rav Yehuda the reason seemed reversed. Plain Rav Yehuda is taken to be Rav Yehuda bar Yeḥezkel. The first flag marks that the theft is publicly known, the second that the offering was stolen. The answer reads the mishna as two clauses: not known, it atones; known, it does not atone, so that people will not say the altar consumes stolen goods. -/
namespace Talmud.StolenSinOfferingPubliclyKnown
open Catalog

def paragraph4 : List String := ["תנן", "על", "חטאת", "הגזולה", "שלא", "נודעה", "לרבים", "שהיא", "מכפרת", "מפני", "תיקון", "המזבח", "בשלמא", "לעולא", "ניחא", "אלא", "לרב", "יהודה", "איפכא", "מיבעי", "ליה"]
def paragraph5 : List String := ["הכי", "נמי", "קאמר", "לא", "נודעה", "מכפרת", "נודעה", "אינה", "מכפרת", "מפני", "תיקון", "המזבח"]

def words : List String := paragraph4 ++ paragraph5
abbrev atones (publiclyKnown robbed : Bool) : Bool := !robbed || !publiclyKnown

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 13).take 2 = ["לעולא", "ניחא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 15).take 3 = ["אלא", "לרב", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 1).take 8 = ["על", "חטאת", "הגזולה", "שלא", "נודעה", "לרבים", "שהיא", "מכפרת"]) ∧
    (atones false true = true ∧ atones true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (k : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 21).take 9 = ["הכי", "נמי", "קאמר", "לא", "נודעה", "מכפרת", "נודעה", "אינה", "מכפרת"]) ∧
    (atones true true = false ∧ atones k false = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.StolenSinOfferingPubliclyKnown
