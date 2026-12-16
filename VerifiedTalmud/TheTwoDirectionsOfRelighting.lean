import VerifiedTalmud.Catalog
/-! 8:6:5. True marks the Jewish party. Either direction in the mixed pair allows the blessing under the stated conditions. The explicit teaching rejects the suggested extension when both parties are gentiles. -/
namespace Talmud.TheTwoDirectionsOfRelighting
open Catalog

def words : List String := ["תַּנִּי", "גּוֹי", "שֶׁהִדְלִיק", "מִיִּשְׂרָאֵל", "וְיִשְׂרָאֵל", "שֶׁהִדְלִיק", "מִגּוֹי.", "נִיחָא", "גּוֹי", "שֶׁהִדְלִיק", "מִיִּשְׂרָאֵל.", "מֵעַתָּה", "אֲפִילוּ", "גוֹי", "מִגּוֹי.", "אַשְׁכַּח", "תַּנִּי", "גוֹי", "מִגּוֹי", "אֵין", "מְבָרְכִין."]

abbrev flame364 (source recipient : Bool) := source || recipient

theorem textualCase (a : Bool) :
    ((words.drop 1).take 6 = ["גּוֹי", "שֶׁהִדְלִיק", "מִיִּשְׂרָאֵל", "וְיִשְׂרָאֵל", "שֶׁהִדְלִיק", "מִגּוֹי."]) ∧
    (flame364 a (!a) = true ∧ flame364 (!a) a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 15).take 6 = ["אַשְׁכַּח", "תַּנִּי", "גוֹי", "מִגּוֹי", "אֵין", "מְבָרְכִין."]) ∧
    (flame364 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoDirectionsOfRelighting
