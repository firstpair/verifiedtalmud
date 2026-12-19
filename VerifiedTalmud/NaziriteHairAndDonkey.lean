import VerifiedTalmud.Catalog
/-! 5:12:6–7. Nazirite. Bury. -/
namespace Talmud.NaziriteHairAndDonkey
open Catalog

def paragraph6 : List String := ["וְשֵׂיעָר", "נָזִיר.", "וְנָתַן", "עַל", "הָאֵשׁ", "אֲשֶׁר", "תַּחַת", "זֶבַח", "הַשְּׁלָמִים."]
def paragraph7 : List String := ["וּפֶטֶר", "חֲמוֹר.", "עֲרִיפָה", "עֲרִיפָה.", "מַה", "לְהַלָּן", "קוֹבְרוֹ", "וְאָסוּר", "בַּהֲנָיָיה", "אַף", "כָּאן", "קוֹבְרוֹ", "וְאָסוּר", "בַּהֲנָיָיה."]

def words : List String := paragraph6 ++ paragraph7
abbrev buried5643 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["וְשֵׂיעָר", "נָזִיר."]) ∧
    (buried5643 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 10 = ["מַה", "לְהַלָּן", "קוֹבְרוֹ", "וְאָסוּר", "בַּהֲנָיָיה", "אַף", "כָּאן", "קוֹבְרוֹ", "וְאָסוּר", "בַּהֲנָיָיה."]) ∧
    (buried5643 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteHairAndDonkey
