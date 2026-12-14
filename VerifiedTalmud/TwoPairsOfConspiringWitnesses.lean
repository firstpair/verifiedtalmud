import VerifiedTalmud.Catalog
/-! 7:3:1. Let v be the value of the animal. The theft witnesses pay double and the slaughter witnesses pay three times the value. The thief pays double and the refuted witnesses pay three times the value, which together make the fivefold payment for an ox. -/
namespace Talmud.TwoPairsOfConspiringWitnesses
open Catalog

def words : List String := ["משנה:", "גָּנַב", "עַל", "פִּי", "שְׁנַיִם", "וְטָבַח", "וּמָכַר", "עַל", "פִּיהֶן", "וְנִמְצְאוּ", "זוֹמְמִין", "מְשַׁלְּמִין", "לוֹ", "אֶת", "הַכֹּל.", "גָּנַב", "עַל", "פִּי", "שְׁנַיִם", "וְטָבַח", "וּמָכַר", "עַל", "פִּי", "שְׁנַיִם", "אֲחֵרִים", "אֵילּוּ", "וָאֵילּוּ", "נִמְצְאוּ", "זוֹמְמִין", "הָרִאשׁוֹנִים", "מְשַׁלְּמִים", "כֶּפֶל", "וְהָאַחֲרוֹנִים", "מְשַׁלְּמִים", "תַּשְׁלוּמֵי", "שְׁלֹשָׁה.", "נִמְצְאוּ", "הָאַחֲרוֹנִים", "זוֹמְמִין", "הוּא", "מְשַׁלֵּם", "תַּשְׁלוּמֵי", "כֶפֶל", "וְהֵם", "מְשַׁלְּמִים", "תַּשְׁלוּמֵי", "שְׁלֹשָׁה.", "אֶחָד", "מִן", "הָאַחֲרוֹנִים", "זוֹמֵם", "בָּטְלָה", "עֵדוּת", "שְׁנִיָיה.", "אֶחָד", "מִן", "הָרִאשׁוֹנִים", "זוֹמֵם", "בָּטְלָה", "כָל", "הָעֵדוּת", "שֶׁאִם", "אֵין", "גְּנֵיבָה", "אֵין", "טְבִיחָה", "וְאֵין", "מְכִירָה."]

theorem textualCase (a b v : Nat) :
    ((words.drop 29).take 6 = ["הָרִאשׁוֹנִים", "מְשַׁלְּמִים", "כֶּפֶל", "וְהָאַחֲרוֹנִים", "מְשַׁלְּמִים", "תַּשְׁלוּמֵי"]) ∧
    (a = 2*v → b = 3*v → b = a + v) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (thief wit v : Nat) :
    ((words.drop 39).take 4 = ["הוּא", "מְשַׁלֵּם", "תַּשְׁלוּמֵי", "כֶפֶל"]) ∧
    (thief = 2*v → wit = 3*v → thief + wit = 5*v) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoPairsOfConspiringWitnesses
