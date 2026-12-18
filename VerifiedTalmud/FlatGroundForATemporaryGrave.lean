import VerifiedTalmud.Catalog
/-! 1:6:3. A temporary grave is a cleavage. Everything flat is called a cleavage. -/
namespace Talmud.FlatGroundForATemporaryGrave
open Catalog

def words : List String := ["וְעוֹשִׂין", "נִבְרֶכֶת", "בַּמּוֹעֵד.", "זֶה", "הַבְּקִיעַ.", "כָּל", "שֶׁהוּא", "תוֹשָׁב", "נִקְרָא", "בְּקִיעַ."]

abbrev cleavage2192 (flat : Bool) := flat

theorem textualCase (f : Bool) :
    ((words.drop 0).take 5 = ["וְעוֹשִׂין", "נִבְרֶכֶת", "בַּמּוֹעֵד.", "זֶה", "הַבְּקִיעַ."]) ∧
    (cleavage2192 f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 5).take 5 = ["כָּל", "שֶׁהוּא", "תוֹשָׁב", "נִקְרָא", "בְּקִיעַ."]) ∧
    (cleavage2192 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlatGroundForATemporaryGrave
