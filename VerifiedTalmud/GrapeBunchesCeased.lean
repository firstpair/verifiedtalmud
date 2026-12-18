import VerifiedTalmud.Catalog
/-! 9:10:1. The flag says whether the two Yoses lived. “No bunch to eat.” -/
namespace Talmud.GrapeBunchesCeased
open Catalog

def words : List String := ["משנה:", "מִשֶּׁמֵּת", "יוֹסֵי", "בֶּן", "יוֹעֶזֶר", "אִישׁ", "צְרֵדָה", "וְיוֹסֵי", "בֶּן", "יוֹחָנָן", "אִישׁ", "יְרוּשָׁלֵם", "בָּטְלוּ", "הָאֶשְׁכּוֹלוֹת", "שֶׁנֶּאֱמַר", "אֵין", "אֶשְׁכּוֹל", "לֶאֱכּוֹל", "בִּיכּוּרָה", "עִוְּתָה", "נַפְשִׁי."]

abbrev bunches3147 (yoseisAlive : Bool) : Bool := yoseisAlive

theorem textualCase  :
    ((words.drop 1).take 13 = ["מִשֶּׁמֵּת", "יוֹסֵי", "בֶּן", "יוֹעֶזֶר", "אִישׁ", "צְרֵדָה", "וְיוֹסֵי", "בֶּן", "יוֹחָנָן", "אִישׁ", "יְרוּשָׁלֵם", "בָּטְלוּ", "הָאֶשְׁכּוֹלוֹת"]) ∧
    (bunches3147 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["שֶׁנֶּאֱמַר", "אֵין", "אֶשְׁכּוֹל", "לֶאֱכּוֹל"]) ∧
    (bunches3147 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GrapeBunchesCeased
