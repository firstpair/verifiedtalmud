import VerifiedTalmud.Catalog
/-! 1:5:1. Assume ten saplings in a bet seah before the new year. Use common area units and bound the necessary area by the field. Use a single flag for the restricted layout without deciding whether the two Hebrew descriptions must coincide. -/
namespace Talmud.TenSaplingsAndTheWholeField
open Catalog

def words : List String := ["משנה:", "עֶשֶׂר", "נְטִיעוֹת", "מְפוּזָּרוֹת", "לְתוֹךְ", "בֵּית", "סְאָה", "חוֹרְשִׁין", "כָּל", "בֵּית", "סְאָה", "בִּשְׁבִילָן", "עַד", "רֹאשׁ", "הַשָּׁנָה.", "הָיוּ", "עֲשׂוּיוֹת", "שׁוּרָה", "וּמוּקָּפוֹת", "עֲטָרָה", "אֵין", "חוֹרְשִׁין", "לָהֶן", "אֶלָּא", "צוֹרְכָן."]

abbrev plough1197 (restricted : Bool) (needed whole : Nat) := if restricted then needed else whole

theorem textualCase (n w : Nat) :
    ((words.drop 1).take 14 = ["עֶשֶׂר", "נְטִיעוֹת", "מְפוּזָּרוֹת", "לְתוֹךְ", "בֵּית", "סְאָה", "חוֹרְשִׁין", "כָּל", "בֵּית", "סְאָה", "בִּשְׁבִילָן", "עַד", "רֹאשׁ", "הַשָּׁנָה."]) ∧
    (n ≤ w → plough1197 false n w = n + (w-n)) := by
  refine ⟨by decide, ?_⟩
  simp [plough1197] <;> omega

theorem consequence (n w : Nat) :
    ((words.drop 15).take 10 = ["הָיוּ", "עֲשׂוּיוֹת", "שׁוּרָה", "וּמוּקָּפוֹת", "עֲטָרָה", "אֵין", "חוֹרְשִׁין", "לָהֶן", "אֶלָּא", "צוֹרְכָן."]) ∧
    (plough1197 true n w < plough1197 false n w ↔ n < w) := by
  refine ⟨by decide, ?_⟩
  simp [plough1197]

end Talmud.TenSaplingsAndTheWholeField
