import VerifiedTalmud.Catalog
/-! 4:7:2. Use the contrast in the opening view and assume no surviving father. Special priority means acquisition beyond the position of an ordinary brother. Track priority separately from any ordinary share in the estate. -/
namespace Talmud.ReleaseAndTheInheritanceComparison
open Catalog

def words : List String := ["הלכה:", "הַחוֹלֵץ", "לִיבִמְתּוֹ", "הֲרֵי", "הוּא", "כְאֶחָד", "מִכָּל", "הָאַחִין", "לַנַּחֲלָה", "כול׳.", "שֶׁלֹּא", "תֹאמַר.", "חֲלִיצָה", "פְטוֹר", "וּבִיאָה", "פְטוֹר.", "כְּמָה", "דְתֵימַר", "הַכּוֹנֵס", "אֶת", "יְבִמְתּוֹ", "זָכָה", "בְנִיכְסֵי", "אָחִיו.", "וְדִכְוָותָהּ", "הַחוֹלֵץ", "לִיבִמְתּוֹ", "זָכָה", "בְנִיכְסֵי", "אָחִיו.", "לְפוּם", "כֵּן", "צָרִיךְ", "מֵימָר", "הֲרֵי", "הוּא", "כְאֶחָד", "מִכָּל", "הָאַחִין", "לַנַּחֲלָה."]

inductive Act1844 where | release | marriage deriving DecidableEq
abbrev frees1844 : Act1844 → Bool | .release => true | .marriage => true
abbrev special1844 : Act1844 → Bool | .release => false | .marriage => true

theorem textualCase  :
    ((words.drop 12).take 4 = ["חֲלִיצָה", "פְטוֹר", "וּבִיאָה", "פְטוֹר."] ∧
     (words.drop 18).take 6 = ["הַכּוֹנֵס", "אֶת", "יְבִמְתּוֹ", "זָכָה", "בְנִיכְסֵי", "אָחִיו."] ∧
     (words.drop 34).take 6 = ["הֲרֵי", "הוּא", "כְאֶחָד", "מִכָּל", "הָאַחִין", "לַנַּחֲלָה."]) ∧
    (¬ ∃ f : Bool → Bool, ∀ a, f (frees1844 a) = special1844 a) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  exact (by decide : false ≠ true) ((h .release).symm.trans (h .marriage))

theorem consequence (a : Act1844) :
    ((words.drop 34).take 6 = ["הֲרֵי", "הוּא", "כְאֶחָד", "מִכָּל", "הָאַחִין", "לַנַּחֲלָה."]) ∧
    ((frees1844 a = true ∧ special1844 a = false) ↔ a = .release) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ReleaseAndTheInheritanceComparison
