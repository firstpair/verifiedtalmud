import VerifiedTalmud.Catalog
/-! 9:2:7–8. The flags mark a town with a court and the town nearest the slain. Only a town with a court is measured to, since “our hands did not spill this blood” is said by judges. The flags mark a town of gentiles and a place near the border. The Rabbis take “the town close to the slain”. The disputant named רבי אלעזר in the Hebrew (Rebbi Eliezer in the English) is left unnamed. -/
namespace Talmud.CourtTownAndTheNearestCity
open Catalog

def paragraph7 : List String := ["נִמְצָא", "סָמוּךְ", "לכפר.", "אֲנִי", "אוֹמֵר", "סַרַקִיִים", "הָרְגוּהוּ.", "לְעִיר", "שֶׁיֵּשׁ", "בָּהּ", "גּוֹיִם.", "אֲנִי", "אוֹמֵר.", "גּוֹיִם", "הָרְגוּהוּ.", "אוֹ", "לְעִיר", "שֶׁאֵין", "בָּהּ", "בֵּית", "דִּין.", "לֹא", "הָיוּ", "מוֹדְדִין", "אֶלָּא", "מֵעִיר", "שֶׁיֵּשׁ", "בָּהּ", "בֵּית", "דִּין.", "דִּכְתִיב", "יָדֵינוּ", "לֹא", "שָׁפְכוּ", "אֶת", "הַדָּם", "הַזֶּה", "וגו׳."]
def paragraph8 : List String := ["מַה", "טַעֲמוֹן", "דְּרַבָּנִין.", "דִּכְתִיב", "וְהָיְתָה", "הָעִיר", "הַקְּרוֹבָה", "אֶל", "הֶחָלָל.", "מַה", "טַעֲמָא", "דְּרִבִּי", "אֱלִעֶזֶר.", "דִּכְתִיב", "וּמָדְדוּ", "אֶל", "הֶעָרִים", "אֲשֶׁר", "סְבִיבוֹת", "הֶחָלָל."]

def words : List String := paragraph7 ++ paragraph8
abbrev measuredFrom (hasCourt nearest : Bool) : Bool := hasCourt && nearest
abbrev suspectGentiles (gentileTown nearBorder : Bool) : Bool := gentileTown || nearBorder

theorem textualCase (c n : Bool) :
    ((words.drop 21).take 9 = ["לֹא", "הָיוּ", "מוֹדְדִין", "אֶלָּא", "מֵעִיר", "שֶׁיֵּשׁ", "בָּהּ", "בֵּית", "דִּין."]) ∧
    (measuredFrom c n = true ↔ c = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases n <;> decide

theorem consequence (g b : Bool) :
    ((words.drop 41).take 6 = ["דִּכְתִיב", "וְהָיְתָה", "הָעִיר", "הַקְּרוֹבָה", "אֶל", "הֶחָלָל."]) ∧
    (suspectGentiles g b = false ↔ g = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases b <;> decide

end Talmud.CourtTownAndTheNearestCity
