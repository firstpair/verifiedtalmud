import VerifiedTalmud.Catalog
/-! 3:3:1–2. The anonymous mishna has them fast but not blow the shofar; Rebbi Akiva has them blow but not fast. The function is true for the Sage who has the surroundings blow. The merit of the field does it: a parcel receives rain by its own merit, whatever falls on its town. The first flag marks the field’s merit, the second rain on the town. -/
namespace Talmud.MeritOfTheFieldBringsRain
open Catalog

def paragraph1 : List String := ["משנה:", "וְכֵן", "עִיר", "שֶׁלֹּא", "יָרְדוּ", "עָלֶיהָ", "גְשָׁמִים", "כַּכָּתוּב", "וְהִמְטַרְתִּי", "עַל", "עִיר", "אֶחָת", "וְעַל", "עִיר", "אַחַת", "לֹא", "אַמְטִיר", "חֶלְקָה", "אַחַת", "תִּימָּטֵר", "וְחֶלְקָה", "אֲשֶׁר", "לֹא", "תַמְטִיר", "עָלֶיהָ", "תִּיבָשׁ:", "אוֹתָהּ", "הָעִיר", "מִתְעַנָּה", "וּמַתְרַעַת", "וְכָל", "סְבִיבוֹתֶיהָ", "מִתְעַנּוֹת", "וְלֹא", "מַתְרִיעוֹת.", "רִבִּי", "עֲקִיבָה", "אוֹמֵר", "מַתְרִיעוֹת", "אֲבָל", "לֹא", "מִתְעַנּוֹת:"]
def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "סִימוֹן.", "כָּתוּב.", "וְהִמְטַרְתִּי", "עַל", "עִיר", "אֶחָת", "וְעַל", "עִיר", "אַחַת", "לֹא", "אַמְטִיר", "חֶלְקָה", "אַחַת", "תִּמָּטֵר", "וְחֶלְקָה", "אֲשֶׁר", "לֹא", "תַמְטִיר", "עָלֶיהָ", "תִּיבָשׁ.", "זְכוּתָא", "דְחַקְלָא", "עָבְדָא."]

def words : List String := paragraph1 ++ paragraph2
abbrev surroundingsBlow (sage : Person) : Bool := decide (sage = «rabbi-akiva»)
abbrev parcelRained (fieldMerit townRained : Bool) : Bool := fieldMerit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 35).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-simon» then decide ((words.drop 44).take 2 = ["רִבִּי", "סִימוֹן."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-simon» = true ∧
     (words.drop 35).take 7 = ["רִבִּי", "עֲקִיבָה", "אוֹמֵר", "מַתְרִיעוֹת", "אֲבָל", "לֹא", "מִתְעַנּוֹת:"]) ∧
    (surroundingsBlow «rabbi-akiva» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-simon» = true ∧
     (words.drop 65).take 3 = ["זְכוּתָא", "דְחַקְלָא", "עָבְדָא."]) ∧
    (parcelRained f t = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

end Talmud.MeritOfTheFieldBringsRain
