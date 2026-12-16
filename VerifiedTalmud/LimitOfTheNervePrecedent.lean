import VerifiedTalmud.Catalog
/-! 90a:5. The objection grants the additional prohibition for an already nonkosher animal under Rabbi Yehuda’s reported ruling. The challenge concerns inference from that precedent. It leaves extension to an existing karet prohibition unproved. -/
namespace Talmud.LimitOfTheNervePrecedent
open Catalog

def words : List String := ["אימר", "דשמעת", "ליה", "לרבי", "יהודה", "בטמאה", "דאיסור", "לאו", "קדשים", "דאיסור", "כרת", "מי", "שמעת", "ליה"]

abbrev follows163 (karet extend : Bool) := !karet || extend

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 5 = ["לרבי", "יהודה", "בטמאה", "דאיסור", "לאו"]) ∧
    (follows163 false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 6 = ["קדשים", "דאיסור", "כרת", "מי", "שמעת", "ליה"]) ∧
    (follows163 true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.LimitOfTheNervePrecedent
