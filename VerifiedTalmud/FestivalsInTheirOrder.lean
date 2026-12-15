import VerifiedTalmud.Catalog
/-! 4b:1. Once three Festivals have passed. The number of Festivals passed is the variable; two do not suffice, three or more do. The three Festivals must pass in order, with Passover first. The first flag says three passed, the second that the count began with Passover. Rabbi Shimon in a mishna or baraita is shimon-bar-yochai by the project convention. -/
namespace Talmud.FestivalsInTheirOrder
open Catalog

def words : List String := ["לקט", "שכחה", "ופאה", "כיון", "שעברו", "עליהן", "שלשה", "רגלים", "עובר", "בבל", "תאחר", "רבי", "שמעון", "אומר", "שלשה", "רגלים", "כסדרן", "וחג", "המצות", "תחלה"]

abbrev delayed (n : Nat) : Prop := 3 ≤ n
abbrev shimonDelay (threePassed pesachFirst : Bool) : Bool := threePassed && pesachFirst

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 8 = ["כיון", "שעברו", "עליהן", "שלשה", "רגלים", "עובר", "בבל", "תאחר"]) ∧
    (delayed (n + 3) ∧ ¬ delayed 2) := by
  refine ⟨by decide, ?_⟩
  unfold delayed
  omega

theorem consequence (t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 6 = ["שלשה", "רגלים", "כסדרן", "וחג", "המצות", "תחלה"]) ∧
    (shimonDelay true true = true ∧ shimonDelay t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FestivalsInTheirOrder
