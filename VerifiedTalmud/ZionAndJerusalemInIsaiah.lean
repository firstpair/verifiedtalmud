import VerifiedTalmud.Catalog
/-! 63b:3. Isaiah 2 supplies the reason for the Sages’ insistence in the calendar dispute. The word of the Lord is paired with Jerusalem in the second half of the verse. -/
namespace Talmud.ZionAndJerusalemInIsaiah
open Catalog

def words : List String := ["וכל", "כך", "למה", "משום", "שנאמר", "(ישעיהו", "ב,", "ג)", "כי", "מציון", "תצא", "תורה", "ודבר", "ה'", "מירושלים"]

abbrev citation561 := words.drop 8

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 5).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     (words.drop 8).take 4 = ["כי", "מציון", "תצא", "תורה"]) ∧
    (citation561.take 4 = ["כי", "מציון", "תצא", "תורה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     (words.drop 12).take 3 = ["ודבר", "ה'", "מירושלים"]) ∧
    (citation561.drop 4 = ["ודבר", "ה'", "מירושלים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZionAndJerusalemInIsaiah
