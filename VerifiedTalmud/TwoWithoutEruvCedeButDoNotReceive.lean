import VerifiedTalmud.Catalog
/-! 6:3:3. The flag marks that the two made an eruv; the number counts the receivers. Two who made an eruv may receive. The flags mark two residents who made no eruv and that they are receiving. They may cede their rights but not receive. -/
namespace Talmud.TwoWithoutEruvCedeButDoNotReceive
open Catalog

def words : List String := ["תַּנֵּי.", "אֶחָד", "שֶׁלֹּא", "עֵירֵב", "נוֹתֵן", "רְשׁוּת", "לִשְׁנַיִם", "שֵׁעֵירְבוּ.", "וְאֵין", "שְׁנַיִם", "שֶׁעֵירְבוּ", "נוֹתְנִין", "רְשׁוּת", "לִאֶחָד", "שֶׁלֹּא", "עֵירֵב.", "וְלֹא", "שְׁנַיִם", "שֶׁעֵירְבוּ", "נוֹתְנִין", "רְשׁוּת", "לִשְׁנַיִם", "שֶׁלֹּא", "עֵירְבוּ.", "וְלֹא", "שְׁנַיִם", "שֶׁלֹּא", "עֵירְבוּ", "נוֹתְנִין", "רְשׁוּת", "לִשְׁנַים", "שֶׁעֵירְבוּ.", "וְאֵין", "שְׁנַיִם", "שֶׁלֹּא", "עֵירְבוּ", "נוֹתְנִין", "רְשׁוּת", "לִשְׁנַיִם", "שֶׁלֹּא", "עֵירֵיבוּ.", "הַכֹּל", "נוֹתְנִין", "רְשׁוּת", "וְנוֹטְלִין", "רְשׁוּת", "חוּץ", "מִשְּׁנַיִם", "שֶׁלֹּא", "עֵירְבוּ", "שֶׁהֵן", "נוֹתְנִין", "רְשׁוּת", "וְאֵינָן", "נוֹטְלִין", "רְשׁוּת."]

abbrev mayReceive (receivers : Nat) (madeEruv : Bool) : Bool := madeEruv || receivers < 2
abbrev allowed (twoWithoutEruv receiving : Bool) : Bool := !(twoWithoutEruv && receiving)

theorem textualCase (e : Bool) :
    ((words.drop 1).take 6 = ["אֶחָד", "שֶׁלֹּא", "עֵירֵב", "נוֹתֵן", "רְשׁוּת", "לִשְׁנַיִם"]) ∧
    (mayReceive 2 true = true ∧ mayReceive 2 e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    ((words.drop 46).take 9 = ["חוּץ", "מִשְּׁנַיִם", "שֶׁלֹּא", "עֵירְבוּ", "שֶׁהֵן", "נוֹתְנִין", "רְשׁוּת", "וְאֵינָן", "נוֹטְלִין"]) ∧
    (allowed true false = true ∧ allowed true true = false ∧ allowed false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoWithoutEruvCedeButDoNotReceive
