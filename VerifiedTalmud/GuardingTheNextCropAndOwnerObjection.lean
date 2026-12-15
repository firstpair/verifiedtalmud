import VerifiedTalmud.Catalog
/-! 1:1:9. The two crop transitions provide a shared setting of residual fruit and a different crop under guard. The worker and objection clauses remain separate premises. Model only the sufficient circumstances in this teaching. Failure to instantiate them establishes no general permission to take produce. -/
namespace Talmud.GuardingTheNextCropAndOwnerObjection
open Catalog

def words : List String := ["נִסְתַּיְיפוּ", "הַתְּאֵנִים", "וְהוּא", "מְשַׁמֵּר", "שָׂדֵהוּ", "מִפְּנֵי", "עֲנָבִים.", "עֲנָבִים", "וְהוּא", "מְשַׁמֵּר", "שָׂדֵהוּ", "מִפְּנֵי", "הַיֶּרֶק", "אִם", "נִכְנַס", "הוּא", "הַפּוֹעֵל", "וּבַעַל", "הַבַּיִת", "מַקְפִּיד", "עָלָיו", "אֲסוּרוֹת", "מִשּׁוּם", "גֶּזֶל."]

abbrev theftCase70 (residual guardedForNext workerEntered ownerObjects : Bool) := residual && guardedForNext && workerEntered && ownerObjects

theorem textualCase (w o : Bool) :
    ((words.drop 0).take 7 = ["נִסְתַּיְיפוּ", "הַתְּאֵנִים", "וְהוּא", "מְשַׁמֵּר", "שָׂדֵהוּ", "מִפְּנֵי", "עֲנָבִים."] ∧
     (words.drop 7).take 6 = ["עֲנָבִים", "וְהוּא", "מְשַׁמֵּר", "שָׂדֵהוּ", "מִפְּנֵי", "הַיֶּרֶק"]) ∧
    (theftCase70 true true w o = true ↔ w = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

theorem consequence (r g : Bool) :
    ((words.drop 13).take 11 = ["אִם", "נִכְנַס", "הוּא", "הַפּוֹעֵל", "וּבַעַל", "הַבַּיִת", "מַקְפִּיד", "עָלָיו", "אֲסוּרוֹת", "מִשּׁוּם", "גֶּזֶל."]) ∧
    (theftCase70 r g true false = false ∧ (theftCase70 r g true true = true ↔ r = true ∧ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

end Talmud.GuardingTheNextCropAndOwnerObjection
