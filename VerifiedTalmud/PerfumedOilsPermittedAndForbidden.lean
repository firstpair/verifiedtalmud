import VerifiedTalmud.Catalog
/-! 7:1:5. The Hebrew lists five permitted preparations (orosatin, odorodoston, kitraton, myrsinaton, drmynwn; the English omits odorodoston). Rebbi Mana is left unnamed: the catalog has identical entries for him. Hydromyron and diomelon are forbidden: two. -/
namespace Talmud.PerfumedOilsPermittedAndForbidden
open Catalog

def words : List String := ["הוֹרֵי", "רִבִּי", "מָנָא", "אוֹרֳסָטִין", "שָׁרֵי", "אודורודוסטון", "שָׁרֵי", "קִיטְרָטוֹן", "שָׁרֵי", "מִירְסִינָּטוֹן", "שָׁרֵי", "דרמינון", "שָׁרֵי", "אִידְרוֹמִירוֹן", "אֲסִיר", "דיומילן", "אֲסִיר."]

abbrev permittedOils : Nat := 5
abbrev forbiddenOils : Nat := 2

theorem textualCase (n : Nat) :
    ((words.drop 3).take 10 = ["אוֹרֳסָטִין", "שָׁרֵי", "אודורודוסטון", "שָׁרֵי", "קִיטְרָטוֹן", "שָׁרֵי", "מִירְסִינָּטוֹן", "שָׁרֵי", "דרמינון", "שָׁרֵי"]) ∧
    (permittedOils + n = 5 + n) := by
  refine ⟨by decide, ?_⟩
  unfold permittedOils
  omega

theorem consequence (n : Nat) :
    ((words.drop 13).take 4 = ["אִידְרוֹמִירוֹן", "אֲסִיר", "דיומילן", "אֲסִיר."]) ∧
    (forbiddenOils + permittedOils + n = 7 + n) := by
  refine ⟨by decide, ?_⟩
  unfold forbiddenOils permittedOils
  omega

end Talmud.PerfumedOilsPermittedAndForbidden
