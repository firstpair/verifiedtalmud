import VerifiedTalmud.Catalog
/-! 10:6:9. Read the family terms with the English edition. Each pair identifies a father and a mother. Order the daughters from the woman’s stepdaughter through the couple’s daughter to the man’s stepdaughter. The earlier spouses are assumed distinct. Start with the woman’s stepdaughter as instructed. The two lists correspond to the odd and even positions in paragraph 1. Check the kinship pattern only. -/
namespace Talmud.AlternatingSistersInTheBlendedFamily
open Catalog

def words : List String := ["[אָמְרוּ", "לוֹ", "מֵתָה", "אִשְׁתֶּךָ", "כול׳.]", "וְהֵיךְ", "עֲבִידָא.", "גְּבַר", "אִית", "לֵיהּ", "בַּר", "וְחוֹרְגָא", "וְאִינְתּוּ", "אִית", "לָהּ", "בַּר", "וְחוֹרְגָה", "וְאַסְבּוֹן", "דֵּין", "לְדִין", "וְאוֹלִידוֹן", "בְּרָא.", "מְשָׁרֵיי", "מִן", "חוֹרְגְתָא", "דְאִיתְתָא."]

abbrev family1854 : List (Nat × Nat) := [(0,0),(0,1),(1,1),(1,2),(2,2)]
abbrev related1854 (a b : Nat × Nat) := a.1 = b.1 ∨ a.2 = b.2

theorem textualCase  :
    ((words.drop 7).take 15 = ["גְּבַר", "אִית", "לֵיהּ", "בַּר", "וְחוֹרְגָא", "וְאִינְתּוּ", "אִית", "לָהּ", "בַּר", "וְחוֹרְגָה", "וְאַסְבּוֹן", "דֵּין", "לְדִין", "וְאוֹלִידוֹן", "בְּרָא."]) ∧
    (family1854.map Prod.fst = [0,0,1,1,2] ∧ family1854.map Prod.snd = [0,1,1,2,2] ∧ family1854.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 4 = ["מְשָׁרֵיי", "מִן", "חוֹרְגְתָא", "דְאִיתְתָא."]) ∧
    ((family1854.getD 0 (9,9)).1 = 0 ∧ [family1854.getD 0 (9,9), family1854.getD 2 (9,9), family1854.getD 4 (9,9)].Pairwise (fun a b => ¬ related1854 a b) ∧ ¬ related1854 (family1854.getD 1 (9,9)) (family1854.getD 3 (9,9))) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlternatingSistersInTheBlendedFamily
