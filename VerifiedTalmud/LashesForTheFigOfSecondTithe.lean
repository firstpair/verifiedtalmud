import VerifiedTalmud.Catalog
/-! 20a:2–3. A non-priest who eats it is flogged twice, for untithed produce and for the teruma in it. The flags mark a priest and eating in Jerusalem; outside Jerusalem the second-tithe prohibition adds one. The Gemara infers that outside Jerusalem he is flogged three times. -/
namespace Talmud.LashesForTheFigOfSecondTithe
open Catalog

def paragraph2 : List String := ["וזר", "שאכלה", "לוקה", "שתים", "שאילו", "בתחלה", "אכלה", "אינו", "לוקה", "אלא", "אחת"]
def paragraph3 : List String := ["טעמא", "דאיתיה", "בירושלים", "הא", "בגבולין", "לוקה", "שלש", "דאע\"ג", "דלאו", "רואה", "פני", "חומה", "דעיילי", "ואפקי"]

def words : List String := paragraph2 ++ paragraph3
abbrev lashes (priest inJerusalem : Bool) : Nat := (if priest then 1 else 2) + (if inJerusalem then 0 else 1)

theorem textualCase  :
    ((words.drop 0).take 4 = ["וזר", "שאכלה", "לוקה", "שתים"]) ∧
    (lashes false true = 2 ∧ lashes true true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["הא", "בגבולין", "לוקה", "שלש"]) ∧
    (lashes false false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LashesForTheFigOfSecondTithe
