import VerifiedTalmud.Catalog
/-! 110a:4. The verse counts “fifty and two hundred”: two hundreds and one fifty. Moses is named in the verse; the princes themselves are unnamed. The flags mark knowing how to intercalate years and knowing how to fix months. The Gemara reads keri’ei mo’ed as those who knew both skills; one alone does not fit the description. -/
namespace Talmud.KoreiMoedTwoHundredFifty
open Catalog

def words : List String := ["(במדבר", "טז,", "ב)", "ויקומו", "לפני", "משה", "ואנשים", "מבני", "ישראל", "חמשים", "ומאתים", "מיוחדים", "שבעדה", "קריאי", "מועד", "שהיו", "יודעים", "לעבר", "שנים", "ולקבוע", "חדשים", "אנשי", "שם", "שהיה", "להם", "שם", "בכל", "העולם"]

abbrev princes (hundreds fifties : Nat) : Nat := hundreds * 100 + fifties * 50
abbrev keriMoed (intercalate fixMonths : Bool) : Bool := intercalate && fixMonths

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 3).take 3 = ["ויקומו", "לפני", "משה"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 9).take 2 = ["חמשים", "ומאתים"]) ∧
    (princes h 1 = 250 ↔ h = 2) := by
  refine ⟨by decide, ?_⟩
  unfold princes
  omega

theorem consequence (i m : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 13).take 8 = ["קריאי", "מועד", "שהיו", "יודעים", "לעבר", "שנים", "ולקבוע", "חדשים"]) ∧
    (keriMoed true false = false ∧ (keriMoed i m = true ↔ (i = true ∧ m = true))) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases m <;> decide

end Talmud.KoreiMoedTwoHundredFifty
