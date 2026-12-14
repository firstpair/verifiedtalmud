import VerifiedTalmud.Catalog
/-! 28b:6–8. The first flag marks Rabbi Yehuda’s expansive reading of “for you.” Without it no preparatory act is permitted, whenever it could have been done. The second flag marks an act that could have been done before the festival. The limiting word excludes those, and the expansive phrase covers the rest. -/
namespace Talmud.FacilitatingActsOnFestival
open Catalog

def paragraph6 : List String := ["מ\"ט", "דת\"ק", "אמר", "קרא", "(שמות", "יב,", "טז)", "הוא", "לבדו", "יעשה", "לכם", "הוא", "ולא", "מכשיריו", "ור'", "יהודה", "אמר", "קרא", "לכם", "לכם", "לכל", "צרכיכם"]
def paragraph7 : List String := ["ות\"ק", "הא", "כתיב", "לכם", "אמר", "לך", "ההוא", "לכם", "ולא", "לנכרים"]
def paragraph8 : List String := ["ואידך", "נמי", "הא", "כתיב", "הוא", "אמר", "לך", "כתיב", "הוא", "וכתיב", "לכם", "ולא", "קשיא", "כאן", "במכשירין", "שאפשר", "לעשותן", "מערב", "יו\"ט", "כאן", "במכשירין", "שאי", "אפשר", "לעשותן", "מערב", "יו\"ט"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev permittedAct (expansiveReading possibleBefore : Bool) := expansiveReading && !possibleBefore

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 1 = ["יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 3 = ["לכם", "לכל", "צרכיכם"]) ∧
    (permittedAct false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 52).take 5 = ["במכשירין", "שאי", "אפשר", "לעשותן", "מערב"]) ∧
    (permittedAct true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FacilitatingActsOnFestival
