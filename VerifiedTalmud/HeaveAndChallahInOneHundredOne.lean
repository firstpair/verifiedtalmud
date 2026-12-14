import VerifiedTalmud.Catalog
/-! 1:6:1. The first input counts the measures of ḥallah or heave, the second the ordinary produce. They are lifted in one hundred and one, that is one part in a hundred parts of ordinary produce. The first flag marks a designation of the whole stock, the second that a remainder was left out. Without a remainder the words have no effect. -/
namespace Talmud.HeaveAndChallahInOneHundredOne
open Catalog

def words : List String := ["משנה:", "הַחַלָּה", "וְהַתְּרוּמָה", "חַיָיבִין", "עֲלֵיהֶן", "מִיתָה", "וְחוֹמֶשׁ", "וָאֲסוּרָה", "לְזָרִים", "וְהֵן", "נִכְסֵי", "כֹהֵן", "וְעוֹלִין", "בְּאֶחָד", "וּמֵאָה", "וּטְעוּנִין", "רְחִיצַת", "יָדַיִם", "וְרַגְלַיִים", "וְהַעֲרֵב", "שֶׁמֶשׁ", "וְאֵינָן", "נִיטָּלִין", "מִן", "הַטָּהוֹר", "עַל", "הַטָּמֵא", "אֶלָּא", "מִן", "הַמּוּקָּף", "וּמִן", "הַדָּבָר", "הַגָּמוּר.", "הָאוֹמֵר", "כָּל", "גּוֹרְנִי", "תְרוּמָה", "וְכָל", "עִיסָּתִי", "חַלָּה", "לֹא", "אָמַר", "כְּלוּם", "עַד", "שֶׁיְישַׁיֵיר", "מִקְצָת."]

abbrev neutralized (forbidden permitted : Nat) : Bool := decide (permitted ≥ 100 * forbidden)
abbrev validDesignation (wholeStock leftRemainder : Bool) : Bool := !wholeStock || leftRemainder

theorem textualCase  :
    ((words.drop 12).take 3 = ["וְעוֹלִין", "בְּאֶחָד", "וּמֵאָה"]) ∧
    (neutralized 1 100 = true ∧ neutralized 1 99 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 33).take 10 = ["הָאוֹמֵר", "כָּל", "גּוֹרְנִי", "תְרוּמָה", "וְכָל", "עִיסָּתִי", "חַלָּה", "לֹא", "אָמַר", "כְּלוּם"]) ∧
    (validDesignation true false = false ∧ validDesignation true true = true ∧ validDesignation false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HeaveAndChallahInOneHundredOne
