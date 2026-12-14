import VerifiedTalmud.Catalog
/-! 38b:10–11. The first flag marks that the preparing day is itself Shabbat or a Festival, the second that the day prepared for is one. Only a weekday prepares for a holy day. The Festival would have prepared it for Shabbat, which the baraita excludes. Rabba is taken as Rabbah bar Naḥmani, Abaye’s teacher. -/
namespace Talmud.NoPreparingFromAHolyDay
open Catalog

def paragraph10 : List String := ["אמר", "רבה", "התם", "משום", "הכנה"]
def paragraph11 : List String := ["דתניא", "(שמות", "טז,", "ה)", "והיה", "ביום", "הששי", "והכינו", "חול", "מכין", "לשבת", "וחול", "מכין", "ליו\"ט", "ואין", "יו\"ט", "מכין", "לשבת", "ואין", "שבת", "מכינה", "ליום", "טוב"]

def words : List String := paragraph10 ++ paragraph11
abbrev validPrep (fromHoly forHoly : Bool) := !fromHoly && forHoly

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["אמר", "רבה", "התם"]) else
  false

theorem textualCase (f t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 13).take 5 = ["חול", "מכין", "לשבת", "וחול", "מכין"]) ∧
    (validPrep f t = true ↔ (f = false ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבה", "התם", "משום", "הכנה"]) ∧
    (validPrep true true = false ∧ validPrep false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoPreparingFromAHolyDay
