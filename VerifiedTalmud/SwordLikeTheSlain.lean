import VerifiedTalmud.Catalog
/-! 14b:1–2. The flags mark that the vessel is metal and that it touched a corpse. “The sword is like the slain” then makes it a primary source. The flags mark that the lamp is metal and that it is earthenware. His reading needs a metal lamp, not an earthenware one. -/
namespace Talmud.SwordLikeTheSlain
open Catalog

def paragraph1 : List String := ["(במדבר", "יט,", "טז)", "בחלל", "חרב", "חרב", "הרי", "הוא", "כחלל", "והויא", "ליה", "אב", "הטומאה", "וקסבר", "שלישי", "מותר", "לעשותו", "ראשון"]
def paragraph2 : List String := ["ומאי", "דוחקיה", "דרב", "יהודה", "לאוקמיה", "בנר", "של", "מתכת", "נוקמיה", "בנר", "של", "חרס"]

def words : List String := paragraph1 ++ paragraph2
abbrev swordIsPrimary (metal touchedCorpse : Bool) : Bool := metal && touchedCorpse
abbrev needsMetalLamp (metal earthenware : Bool) : Bool := metal && !earthenware

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 20).take 2 = ["דרב", "יהודה"]) else
  false

theorem textualCase (m t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 4 = ["חרב", "הרי", "הוא", "כחלל"]) ∧
    (swordIsPrimary m t = true ↔ m = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases t <;> decide

theorem consequence (m e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 22).take 4 = ["לאוקמיה", "בנר", "של", "מתכת"]) ∧
    (needsMetalLamp m e = true ↔ m = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

end Talmud.SwordLikeTheSlain
