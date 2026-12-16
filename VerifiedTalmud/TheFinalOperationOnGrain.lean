import VerifiedTalmud.Catalog
/-! 4:1:3. Count stages for the intended use. Reaching the final stage fixes liability in the example but does not establish it when another stage remains. The plucked kernels are ready for direct consumption while dough still requires work. The index of the last required operation therefore depends on intended use. -/
namespace Talmud.TheFinalOperationOnGrain
open Catalog

def words : List String := ["הַכּוֹבֵשׁ", "עַד", "שֶׁיִּכְבּוֹשׁ", "כָּל", "צוֹרְכּוֹ", "הַשּׁוֹלֵק", "עַד", "שֶׁיִּשְׁלוֹק", "כָּל", "צָרְכּוֹ.", "נִשְׁמְעִינָהּ", "מִן", "הָדָא", "הַמְהַבְהֵב", "שִׁיבּוֹלִין", "בָּאוֹר", "נִטְבְּלוּ.", "בְּלֹא", "כָךְ", "אֵינָן", "מְחוּסָּרִין", "מְלָאכָה", "עַל", "יְדֵי", "הָאוֹר.", "שַׁנְיָיא", "הִיא", "שֶׁהוּא", "גְמַר", "מְלַאכְתּוֹ.", "וְיֵידָא", "אָמְרָה", "דָא", "הַמְקַטֵּף", "שִׁיבֳּלִין", "לְעִיסָתוֹ", "לְאוֹכְלָן", "מְלִילוֹת", "נִטְבְּלוּ", "לַעֲשׂוֹתָן", "עִיסָּה", "לֹא", "נִטְבְּלוּ."]

abbrev complete392 (done required : Nat) := required ≤ done

theorem textualCase (n : Nat) :
    ((words.drop 25).take 5 = ["שַׁנְיָיא", "הִיא", "שֶׁהוּא", "גְמַר", "מְלַאכְתּוֹ."]) ∧
    (complete392 n n ∧ ¬ complete392 n (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold complete392
  omega

theorem consequence (n r d : Nat) :
    ((words.drop 36).take 7 = ["לְאוֹכְלָן", "מְלִילוֹת", "נִטְבְּלוּ", "לַעֲשׂוֹתָן", "עִיסָּה", "לֹא", "נִטְבְּלוּ."]) ∧
    (complete392 n r ∧ ¬ complete392 n d ↔ r ≤ n ∧ n < d) := by
  refine ⟨by decide, ?_⟩
  unfold complete392
  omega

end Talmud.TheFinalOperationOnGrain
