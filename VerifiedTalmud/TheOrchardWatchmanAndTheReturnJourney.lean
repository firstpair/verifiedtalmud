import VerifiedTalmud.Catalog
/-! 8:2:6. The preceding teaching imposes up to four mil ahead but no backtracking. For positive distances the two classifications differ only within the forward limit. The comparison with the person already at home places the stationary watchman on the no-detour side. This addresses travel alone. -/
namespace Talmud.TheOrchardWatchmanAndTheReturnJourney
open Catalog

def words : List String := ["שׁוֹמְרֵי", "גַּנּוֹת", "וּפַרְדֵּיסִים", "מַה", "אַתְּ", "עֲבַד", "לָהוֹן", "כְּלִפְנֵיהֶן", "כִּלְאַחֲרֵיהֶן.", "נִשְׁמְעִינָהּ", "מִן", "הֲדָא", "הָאִשָּׁה", "יוֹשֶׁבֶת", "וְקוֹצָה", "חַלָּתָהּ", "עֲרוּמָה", "מִפְּנֵי", "שֶׁהִיא", "יְכוֹלָה", "לְכַסּוֹת", "אֶת", "עַצְמָהּ", "אֲבָל", "לֹא", "הָאִישׁ.", "וַהֲדָא", "אִשֶָּׁה", "לֹא", "בְתוֹךְ", "הַבַּיִת", "הִיא", "יוֹשֶׁבֶת", "וְאַתְּ", "אֲמַר", "אֵין", "מַטְרִיחִין", "עָלֶיהָ.", "וְכַאן", "אֵין", "מַטְרִיחִין", "עָלָיו."]

abbrev burden1022 (forward : Bool) (distance : Nat) := forward = true ∧ 0 < distance ∧ distance ≤ 4

theorem textualCase (d : Nat) :
    ((words.drop 0).take 9 = ["שׁוֹמְרֵי", "גַּנּוֹת", "וּפַרְדֵּיסִים", "מַה", "אַתְּ", "עֲבַד", "לָהוֹן", "כְּלִפְנֵיהֶן", "כִּלְאַחֲרֵיהֶן."]) ∧
    ((burden1022 true d ∧ ¬ burden1022 false d) ↔ 0 < d ∧ d ≤ 4) := by
  refine ⟨by decide, ?_⟩
  simp [burden1022]

theorem consequence (d : Nat) :
    ((words.drop 33).take 5 = ["וְאַתְּ", "אֲמַר", "אֵין", "מַטְרִיחִין", "עָלֶיהָ."] ∧
     (words.drop 38).take 4 = ["וְכַאן", "אֵין", "מַטְרִיחִין", "עָלָיו."]) ∧
    (¬ burden1022 false d) := by
  refine ⟨by decide, ?_⟩
  simp [burden1022]

end Talmud.TheOrchardWatchmanAndTheReturnJourney
