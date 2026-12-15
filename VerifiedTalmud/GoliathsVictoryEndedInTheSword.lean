import VerifiedTalmud.Catalog
/-! 8:3:1. The first flag marks reliance on the Omnipresent, the second reliance on a human champion. Goliath fell by the sword and the Philistines with him. The flags are as before. Israel comes with the victory of God, not of flesh and blood. -/
namespace Talmud.GoliathsVictoryEndedInTheSword
open Catalog

def words : List String := ["משנה:", "אַל", "יֵרַךְ", "לְבַבְכֶם", "אַל", "תִּירְאוּ", "וְאַל", "תַּחְפְּזוּ", "וְאַל", "תַּעַרְצוּ", "מִפְּנֵיהֶם.", "אַל", "יֵרַךְ", "לְבַבְכֶם", "מִפְּנֵי", "צָהֳלַת", "סוּסִים", "וְצִיחְצוּחַ", "חֲרָבוֹת.", "אַל", "תִּירְאוּ", "מִפְּנֵי", "הֲגָפַת", "הַתְּרִיסִין", "וְשִׁפְעַת", "הַקַּלִּגַּסִים.", "אַל", "תַּחְפְּזוּ", "מִקּוֹל", "קְרָנוֹת", "אַל", "תַּעַרְצוּ", "מִפְּנֵי", "קוֹל", "צְוָחוֹת.", "כִּי", "יי", "אֱלֹהֵיכֶם", "הַהוֹלֵךְ", "עִמָּכֶם", "לְהִלָּחֵם", "לָכֶם", "עִם", "אוֹיְבֵיכֶם", "לְהוֹשִׁיעַ", "אֶתְכֶם.", "הֵן", "בָּאִין", "בְּנִצָחַת", "בָּשָׂר", "וְדָם", "וְאַתֶּם", "בָּאִין", "בְּנִצְחוֹנוֹ", "שֶׁל", "הַמָּקוֹם.", "פְּלִשְׁתִּים", "בָּאוּ", "בְנִצְחוֹנוֹ", "שֶׁל", "גָּלְיָת", "מֶה", "הָיָה", "בְסוֹפוֹ.", "לַסּוֹף", "נָפַל", "בַּחֶרֶב", "וְהֵם", "נָפְלוּ", "עִמּוֹ.", "אֲבָל", "אַתֶּם", "אֵין", "אַתֶּם", "כֵּן", "אֶלָּא", "כִּי", "יי", "אֱלֹהֵיכֶם", "הַהוֹלֵךְ", "עִמָּכֶם", "לְהִלָּחֵם", "לָכֶם", "וגו׳", "זֶה", "מַחֲנֶה", "הָאָרוֹן."]

abbrev prevails (relyOnGod relyOnHero : Bool) : Bool := relyOnGod && !relyOnHero

def inPassage (p : Person) : Bool :=
  if p = «goliath» then decide ((words.drop 58).take 3 = ["בְנִצְחוֹנוֹ", "שֶׁל", "גָּלְיָת"]) else
  false

theorem textualCase  :
    (inPassage «goliath» = true ∧
     (words.drop 56).take 7 = ["פְּלִשְׁתִּים", "בָּאוּ", "בְנִצְחוֹנוֹ", "שֶׁל", "גָּלְיָת", "מֶה", "הָיָה"]) ∧
    (prevails false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «goliath» = true ∧
     (words.drop 46).take 9 = ["הֵן", "בָּאִין", "בְּנִצָחַת", "בָּשָׂר", "וְדָם", "וְאַתֶּם", "בָּאִין", "בְּנִצְחוֹנוֹ", "שֶׁל"]) ∧
    (prevails true h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.GoliathsVictoryEndedInTheSword
