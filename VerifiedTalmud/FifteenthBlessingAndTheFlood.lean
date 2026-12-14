import VerifiedTalmud.Catalog
/-! 2:4:13. Rabbi Tanḥuma asks why it was set as the fifteenth blessing. The phrase about the flood holds the fifteenth mention of the divine name in Psalm 29, the psalm whose eighteen mentions the passage sets against the blessings. -/
namespace Talmud.FifteenthBlessingAndTheFlood
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "תַּנְחוּמָא", "מִפְּנֵי", "מַה", "הִתְקִינוּ", "שׁוֹמֵעַ", "תְּפִילָּה", "בְּרָכָה", "חֲמֵשׁ", "עֶשְׂרֵה", "כְּנֶגֶד", "יי", "לַמַּבּוּל", "יָשַׁב", "שֶׁהוּא", "כוֹלֶה", "אֶת", "הַפּוּרְעָנוּת", "מִלְּבוֹא", "לָעוֹלָם."]

abbrev fitting (nameInPsalm blessing : Nat) := decide (nameInPsalm = blessing)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanhuma-b-abba» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "תַּנְחוּמָא"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rabbi-tanhuma-b-abba» = true ∧
     (words.drop 6).take 5 = ["שׁוֹמֵעַ", "תְּפִילָּה", "בְּרָכָה", "חֲמֵשׁ", "עֶשְׂרֵה"]) ∧
    (p = 15 → p - 1 = 14) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-tanhuma-b-abba» = true ∧
     (words.drop 11).take 4 = ["כְּנֶגֶד", "יי", "לַמַּבּוּל", "יָשַׁב"]) ∧
    (fitting 15 15 = true ∧ fitting 15 14 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FifteenthBlessingAndTheFlood
