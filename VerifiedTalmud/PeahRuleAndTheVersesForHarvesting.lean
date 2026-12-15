import VerifiedTalmud.Catalog
/-! 1:4:1–2. Whatever is food, guarded, grows from the earth, is harvested at once and is stored is subject to peah. The five flags mark these conditions. “To harvest” adds plucking and “your harvest” adds uprooting. The flags mark plucking and uprooting. -/
namespace Talmud.PeahRuleAndTheVersesForHarvesting
open Catalog

def paragraph1 : List String := ["משנה:", "כְּלָל", "אָמְרוּ", "בְּפֵיאָה", "כָּל", "שֶׁהוּא", "אוֹכֶל", "וְנִשְׁמָר", "וְגִידּוּלָיו", "מִן", "הָאָרֶץ", "וּלְקִיטָתוֹ", "כְּאַחַת", "וּמַכְנִיסוֹ", "לְקִיּוּם", "חַיָיב", "בְּפֵיאָה.", "וְהַתְּבוּאָה", "וְהַקִּטְנִית", "בְּכְלָל", "זֶה.", "וּבְאִילָן", "הָאוֹג", "וְהֶחָרוּבִין", "הָאֶגּוֹזִים", "וְהַשְּׁקֵידִים", "הַגְּפָנִים", "וְהָרִימּוֹנִים", "הַזֵּיתִים", "וְהַתְּמָרִים", "חַיָיבִין", "בְּפֵיאָה."]
def paragraph2 : List String := ["הלכה:", "וּבְקֻצְרְכֶם", "אֵין", "לִי", "אֶלָּא", "קוֹצֵר.", "תּוֹלֵשׁ", "מְנַיִין", "תַּלמוּד", "לוֹמַר", "לִקְצוֹר.", "עוֹקֵר", "מְנַיִין", "תַּלמוּד", "לוֹמַר", "קְצִירְךָ.", "אֵין", "לִי", "אֶלָּא", "תְבוּאָה.", "קִיטְנִית", "מְנַיִין", "תַּלמוּד", "לוֹמַר", "בְּאַרְצְכֶם.", "אִילָנוֹת", "מְנַיִין", "תַּלמוּד", "לוֹמַר", "שָׂדְךָ."]

def words : List String := paragraph1 ++ paragraph2
abbrev peah (food guarded ground once stored : Bool) : Bool := food && guarded && ground && once && stored
abbrev included (pluck uproot : Bool) : Bool := pluck || uproot

theorem textualCase (g e o s : Bool) :
    ((words.drop 4).take 13 = ["כָּל", "שֶׁהוּא", "אוֹכֶל", "וְנִשְׁמָר", "וְגִידּוּלָיו", "מִן", "הָאָרֶץ", "וּלְקִיטָתוֹ", "כְּאַחַת", "וּמַכְנִיסוֹ", "לְקִיּוּם", "חַיָיב", "בְּפֵיאָה."]) ∧
    (peah true true true true s = s ∧ peah false g e o s = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> cases o <;> cases s <;> decide

theorem consequence (u : Bool) :
    ((words.drop 38).take 10 = ["תּוֹלֵשׁ", "מְנַיִין", "תַּלמוּד", "לוֹמַר", "לִקְצוֹר.", "עוֹקֵר", "מְנַיִין", "תַּלמוּד", "לוֹמַר", "קְצִירְךָ."]) ∧
    (included true u = true ∧ included false u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.PeahRuleAndTheVersesForHarvesting
