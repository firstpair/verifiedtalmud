import VerifiedTalmud.Catalog
/-! 1:3:1. Assume adequate appraisal and enough witnesses. Isolate the two stated status tests for those witnesses and the venue. Model the inclusion illustrated by Rabbi Yishmael as extending the class of litigants subject to the rules. It does not alter the separate evidence conditions. In the half-damage illustration, take the total as an even number of accounting units and the payment as a transfer no larger than the loss. -/
namespace Talmud.ValuationAndSharedLoss
open Catalog

def words : List String := ["משנה:", "שׁוּם", "כֶּסֶף", "שָׁוֶה", "כֶסֶף", "בִּפְנֵי", "בֵית", "דִּין", "וְעַל", "פִּי", "עֵדִים", "בְּנֵוּ", "חוֹרִין", "בְּנֵי", "בְרִית.", "וְהַנָּשִׁים", "בְּכְלָל", "הַנֶּזֶק", "וְהַנִּיזָּק", "וְהַמַּזִּיק", "בְּתַשְׁלוּמִין."]
def context1s3p2 : List String := ["הלכה:", "שּׁוּם", "כֶּסֶף", "שָׁוֶה", "כֶסֶף", "כול׳.", "אֵין", "אוֹמְרִים", "תֵּצֵא", "פָרָה", "בְטַלִּית.", "אֶלָּא", "שָׁמִין", "אֶת", "הַנְּכָסִין", "בְּבֵית", "דִּין.", "שָׁוֶה", "כֶסֶף.", "מְלַמֵּד", "שֶׁאֵין", "בֵּית", "דִּין", "שָׁמִין", "אֶלָּא", "נְכָסִים", "שֶׁיֵּשׁ", "לָהֶן", "אַחְרָיוּת.", "וְאִם", "תָּפַשׂ", "הַנִּיזָּק", "בִּמְטַלְטְלִין", "שָׁמִין", "לוֹ", "מֵהֶן.", "בִּפְנֵי", "בֵית", "דִּין.", "מְלַמֵּד", "שֶׁאֵין", "שָׁמִין", "לוֹ", "אֶלָּא", "בִּפְנֵי", "בֵית", "דִּין.", "עַל", "פִּי", "עֵדִים.", "שֶׁאֵין", "שָׁמִין", "אֶלָּא", "עַל", "פִּי", "עֵדִים.", "בְּנֵי", "חוֹרִין", "וּבְנֵי", "בְרִית.", "יָצְאוּ", "גּוֹיִם", "וַעֲבָדִים", "וּפְסוּלֵי", "עֵדוּת.", "וְנָשִׁים", "בְּכְלָל", "הַנֶּזֶק.", "לְפִי", "שֶׁלֹּא", "תָפַשׂ", "הַכָּתוּב", "אֶלָּא", "אֶת", "הָאִישׁ", "צָרִיךְ", "לְרַבּוֹת", "אֶת", "הָאִשָּׁה.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "וְאֵלֶּה", "הַמִּשְׁפָּטִים", "אֲשֶׁר", "תָּשִׂים", "לִפְנֵיהֶם.", "וְהַנִּיזָּק", "וְהַמַּזִּיק", "בְּתַשְׁלוּמִין.", "מְשַׁלְּמִין", "חֲצִי", "נֶזֶק.", "מִיכַּן", "שֶׁמְּחַצִּין", "אֶת", "הַנֶּזֶק.", "מִיכָּן", "שֶׁזֶּה", "מַפְסִיד", "חֲצִי", "נֶזֶק", "וְזֶה", "מַפְסִיד", "חֲצִי", "נֶזֶק."]


def established (court free covenant : Bool) := court && free && covenant
def covered (man woman : Bool) := man || woman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context1s3p2.drop 79).take 3 = ["תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל."]) else
  false

theorem evidence (c f b : Bool) :
    ((words.drop 1).take 14 = ["שׁוּם", "כֶּסֶף", "שָׁוֶה", "כֶסֶף", "בִּפְנֵי", "בֵית", "דִּין", "וְעַל", "פִּי", "עֵדִים", "בְּנֵוּ", "חוֹרִין", "בְּנֵי", "בְרִית."]) ∧
    (established c f b ≠ c ↔ c = true ∧ (f = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> cases b <;> decide

theorem inclusion (m w : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 3 = ["וְהַנָּשִׁים", "בְּכְלָל", "הַנֶּזֶק"]) ∧
    (covered m w ≠ m ↔ m = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem halfDamages (p h : Nat) :
    ((context1s3p2.drop 97).take 9 = ["מִיכָּן", "שֶׁזֶּה", "מַפְסִיד", "חֲצִי", "נֶזֶק", "וְזֶה", "מַפְסִיד", "חֲצִי", "נֶזֶק."] ∧
     (words.drop 18).take 3 = ["וְהַנִּיזָּק", "וְהַמַּזִּיק", "בְּתַשְׁלוּמִין."]) ∧
    (p ≤ 2 * h → (p = 2 * h - p ↔ p = h)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ValuationAndSharedLoss
