import VerifiedTalmud.Catalog
/-! 1:1:1. The seed represents membership in one of the fifteen classes. Each successor is a qualifying co-wife link, carrying the joint exemption from both procedures. Induct on the number of links. The model tracks only this source of exemption and presupposes a qualifying link at every step. -/
namespace Talmud.UnboundedChainsOfExemptCoWives
open Catalog

def words : List String := ["משנה:", "חֲמֵשׁ", "עֶשְׂרֵה", "נָשִׁים", "פּוֹטְרוֹת", "צָרוֹתֵיהֶן", "וְצָרוֹת", "צָרוֹתֵיהֶן", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִּבּוּם", "עַד", "סוֹף", "העוֹלָם.", "וְאֵלּוּ", "הֵן", "בִּתּוֹ", "וּבַת", "בִּתּוֹ", "וּבַת", "בְּנוֹ", "בַּת", "אִשְׁתּוֹ", "וּבַת", "בְּנָהּ", "וּבַת", "בִּתָּהּ", "חֲמוֹתוֹ", "וְאֵם", "חֲמוֹתוֹ", "וְאֵם", "חָמִיו", "אֲחוֹתוֹ", "וַאֲחוֹת", "אִמּוֹ", "וַאֲחוֹת", "אִשְׁתּוֹ", "אֵשֶׁת", "אָחִיו", "מֵאִמּוֹ", "וְאֵשֶׁת", "אָחִיו", "שֶׁלֹּא", "הָיָה", "בְעוֹלָמוֹ", "וְכַלָּתוֹ."]

def exempt72 (seed : Bool) : Nat → Bool
  | 0 => seed
  | n+1 => exempt72 seed n

theorem textualCase  :
    ((words.drop 1).take 11 = ["חֲמֵשׁ", "עֶשְׂרֵה", "נָשִׁים", "פּוֹטְרוֹת", "צָרוֹתֵיהֶן", "וְצָרוֹת", "צָרוֹתֵיהֶן", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִּבּוּם"]) ∧
    (exempt72 true 1 = true ∧ exempt72 true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (seed : Bool) (n : Nat) :
    ((words.drop 6).take 9 = ["וְצָרוֹת", "צָרוֹתֵיהֶן", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִּבּוּם", "עַד", "סוֹף", "העוֹלָם."]) ∧
    (exempt72 seed n = seed) := by
  refine ⟨by decide, ?_⟩
  induction n with
    | zero => rfl
    | succ n ih => exact ih

end Talmud.UnboundedChainsOfExemptCoWives
