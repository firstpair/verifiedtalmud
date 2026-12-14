import VerifiedTalmud.Catalog
/-! 3:1:6–7. The stone no longer rests where he placed it; the first flag marks the wind. Here a person, not the wind, moved the stone; again it is not where the owner left it. -/
namespace Talmud.StoneMovedFromThePublicDomain
open Catalog

def paragraph6 : List String := ["הִנִּיחַ", "אַבְנוֹ", "בִּרְשׁוּת", "הָרַבִּים", "וּבָאת", "הָרוּחַ", "וְהִפְרִיחָתָהּ", "לִרְשׁוּת", "הַיָּחִיד", "וּבָא", "אַחֵר", "וְנִתְקַל", "בָּהּ.", "מַהוּ", "שֶׁיְּהֵא", "חַיָיב", "בְּנִזְקוֹ."]
def paragraph7 : List String := ["הִנִּיחַ", "אַבְנוֹ", "בִּרְשׁוּת", "הָרַבִּים", "וּבָא", "אַחֵר", "וְנִתְקַל", "בָּהּ", "וְהִתִּיזָהּ", "לִרְשׁוּת", "הַיָּחִיד", "וּבָא", "אַחֵר", "וְנִתְקַל", "בָּהּ.", "מַהוּ", "שֶׁיְּהֵא", "חַיָיב", "בְּנִזְקוֹ."]

def words : List String := paragraph6 ++ paragraph7
abbrev restsWherePlaced (movedByWind movedByPerson : Bool) := !movedByWind && !movedByPerson

theorem textualCase (p : Bool) :
    ((words.drop 4).take 5 = ["וּבָאת", "הָרוּחַ", "וְהִפְרִיחָתָהּ", "לִרְשׁוּת", "הַיָּחִיד"]) ∧
    (restsWherePlaced true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    ((words.drop 21).take 7 = ["וּבָא", "אַחֵר", "וְנִתְקַל", "בָּהּ", "וְהִתִּיזָהּ", "לִרְשׁוּת", "הַיָּחִיד"]) ∧
    (restsWherePlaced w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.StoneMovedFromThePublicDomain
