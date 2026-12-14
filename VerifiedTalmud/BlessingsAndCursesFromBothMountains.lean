import VerifiedTalmud.Catalog
/-! 7:4:3. The flags mark a group on Gerizim, a blessing, and the reading of “the blessings and the curses” for both. Both groups recited both; without that verse those on Ebal would not have blessed. The flags mark a group on Gerizim, a blessing just said, and “all the people shall answer”. All answered after both; without the verse those on Ebal would answer only after curses. -/
namespace Talmud.BlessingsAndCursesFromBothMountains
open Catalog

def words : List String := ["יָכוֹל", "אֵילּוּ", "שֶׁבְּהַר", "גְּרִיזִים", "הָיוּ", "אוֹמְרִים", "בְּרָכוֹת", "וְאֵילּוּ", "שֶׁבְּהַר", "עֵיבָל", "הָיוּ", "אוֹמְרִים", "קְלָלוֹת.", "תַּלְמוּד", "לוֹמַר", "הַבְּרָכוֹת", "וְהַקֵּלָלוֹת.", "אֵילּוּ", "וָאֵילּוּ", "הָיוּ", "אוֹמְרִים", "בְּרָכוֹת", "וּקְלָלוֹת.", "יָכוֹל", "מִשֶׁהָיוּ", "אוֹמְרִים", "הַבְּרָכוֹת", "הָיוּ", "אוֹמְרִים", "הַקְּלָלוֹת.", "תַּלְמוּד", "לוֹמַר", "הַבְּרָכָה", "וְהַקְּלָלָה.", "בְּרָכָה", "אַחַת", "וּקְלָלָה", "אַחַת.", "יָכוֹל", "אֵילּוּ", "שֶׁבְּהַר", "גְּרִיזִים", "הָיוּ", "עוֹנִין", "אַחַר", "הַבְּרָכוֹת", "אָמֵן.", "וְאֵילּוּ", "שֶׁבְּהַר", "עֵיבָל", "הָיוּ", "עוֹנִין", "אַחַר", "הַקְּלָלוֹת", "אָמֵן.", "תַּלְמוּד", "לוֹמַר", "וְעָנוּ", "כָל", "הָעָם", "וְאָמְרוּ", "אָמֵן.", "אֵילּוּ", "וָאֵילּוּ", "הָיוּ", "עוֹנִין", "אַחַר", "הַבְּרָכוֹת", "וְאַחַר", "הַקְּלָלוֹת", "אָמֵן.", "הָא", "כֵיצַד.", "בְּשָׁעָה", "שֶׁהָיוּ", "אוֹמְרִים", "בְּרָכוֹת", "הָיוּ", "הוֹפְכִין", "פְּנֵיהֶן", "כְּלַפֵּי", "הַר", "גְּרִיזִים.", "וּבְשָׁעָה", "שֶׁהָיוּ", "אוֹמְרִים", "קְלָלוֹת", "הָיוּ", "הוֹפְכִין", "פְּנֵיהֶן", "כְּלַפֵּי", "הַר", "עֵיבָל."]

abbrev recites (onGerizim blessing bothSides : Bool) := bothSides || (onGerizim == blessing)
abbrev answersAmen (onGerizim afterBlessing allPeople : Bool) := allPeople || (onGerizim == afterBlessing)

theorem textualCase (s b : Bool) :
    ((words.drop 17).take 6 = ["אֵילּוּ", "וָאֵילּוּ", "הָיוּ", "אוֹמְרִים", "בְּרָכוֹת", "וּקְלָלוֹת."]) ∧
    (recites s b true = true ∧ recites false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (s a : Bool) :
    ((words.drop 62).take 9 = ["אֵילּוּ", "וָאֵילּוּ", "הָיוּ", "עוֹנִין", "אַחַר", "הַבְּרָכוֹת", "וְאַחַר", "הַקְּלָלוֹת", "אָמֵן."]) ∧
    (answersAmen s a true = true ∧ answersAmen false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.BlessingsAndCursesFromBothMountains
