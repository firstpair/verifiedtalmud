import VerifiedTalmud.Catalog
/-! 14a:16. The verse names her and calls her a prophetess outright. The first flag says the woman is named, the second that the verse calls her a prophetess. She made wicks for the Sanctuary, whose flames are lappidot. The first flag says she made wicks, the second that they were for the Sanctuary. Lappidoth is read as a description, so no person is named for him. -/
namespace Talmud.DeborahMadeWicks
open Catalog

def words : List String := ["דבורה", "דכתיב", "(שופטים", "ד,", "ד)", "ודבורה", "אשה", "נביאה", "אשת", "לפידות", "מאי", "אשת", "לפידות", "שהיתה", "עושה", "פתילות", "למקדש"]

abbrev countedProphetess (named versePropheteess : Bool) : Bool := named && versePropheteess
abbrev calledLappidoth (madeWicks forSanctuary : Bool) : Bool := madeWicks && forSanctuary

def inPassage (p : Person) : Bool :=
  if p = «deborah» then decide ((words.drop 5).take 3 = ["ודבורה", "אשה", "נביאה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «deborah» = true ∧
     (words.drop 5).take 3 = ["ודבורה", "אשה", "נביאה"]) ∧
    (countedProphetess true true = true ∧ countedProphetess n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (w : Bool) :
    (inPassage «deborah» = true ∧
     (words.drop 13).take 4 = ["שהיתה", "עושה", "פתילות", "למקדש"]) ∧
    (calledLappidoth true true = true ∧ calledLappidoth w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DeborahMadeWicks
