import VerifiedTalmud.Catalog
/-! 9:3:5. Impurity. Due to impurity. -/
namespace Talmud.SecondPesachOverridesImpurity
open Catalog

def words : List String := ["וְדוֹחֶה", "אֶת", "הַטּוּמְאָה.", "אָמַרְתָּ.", "כָּל", "עַצְמוֹ", "אֵינוֹ", "בָא", "אֶלָּא", "מִפְּנֵי", "הַטּוּמְאָה.", "וְאַתְּ", "אָמַר.", "דּוֹחֶה", "אֶת", "הַטּוּמְאָה."]

abbrev overrides5460 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["וְדוֹחֶה", "אֶת", "הַטּוּמְאָה."]) ∧
    (overrides5460 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 7 = ["כָּל", "עַצְמוֹ", "אֵינוֹ", "בָא", "אֶלָּא", "מִפְּנֵי", "הַטּוּמְאָה."]) ∧
    (overrides5460 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondPesachOverridesImpurity
