import VerifiedTalmud.Catalog
/-! 5:5:2. The Halakhah says there is no difference whether it intended the woman or another; the owner is liable either way. The flags mark the two intentions. A human who intended to hurt another and struck the woman pays for the children; the clause about the bull was taught for the sake of this one. Abba bar Rav Ḥana, who explains this, has no catalog entry. -/
namespace Talmud.BullIntendingAnotherBull
open Catalog

def words : List String := ["הלכה:", "שׁוֹר", "שֶׁהָיָה", "מִתְכַּוֵּין", "כול׳.", "שׁוֹר", "שֶׁהָיָה", "מִתְכַּוֵּין", "לַחֲבֵירוֹ.", "הָא", "אִם", "הָיָה", "מִתְכַּוֵּין", "לָאִשָּׁה", "חַיָיב.", "וְלֹא", "שַׁנְיָיא", "הִיא", "בֵּין", "שֶׁהוּא", "מִתְכַּוֵּין", "לְהַכּוֹת", "אֶת", "הָאִשָּׁה", "בֵּין", "שֶׁנִּתְכַּוֵון", "לְהַכּוֹת", "חֲבֵירוֹ.", "וְלָמָּה", "תַנִּינָהּ", "הָכָא.", "אָמַר", "אַבָּא", "בַּר", "רַב", "חָנָה.", "בְּגִין", "מַתְנֵי", "הָא", "דְבַתְרָהּ.", "אָדָם", "שֶׁהָיָה", "מִתְכַּוֵּין", "לַחֲבֵירוֹ", "וְהִכָּה", "אֶת", "הָאִשָּׁה", "וְיָצְאוּ", "יְלָדֶיהָ", "מְשַׁלֵּם", "דְּמֵי", "וְולָדוֹת."]

abbrev liable (intendedWoman intendedOther : Bool) : Bool := intendedWoman || intendedOther
abbrev paysForChildren (human intendedOther : Bool) : Bool := human

theorem textualCase (w o : Bool) :
    ((words.drop 15).take 3 = ["וְלֹא", "שַׁנְיָיא", "הִיא"]) ∧
    (liable w o = true ↔ w = true ∨ o = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 49).take 3 = ["מְשַׁלֵּם", "דְּמֵי", "וְולָדוֹת."]) ∧
    (paysForChildren true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BullIntendingAnotherBull
