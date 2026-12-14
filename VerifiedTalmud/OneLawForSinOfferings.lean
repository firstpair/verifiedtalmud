import VerifiedTalmud.Catalog
/-! 9b:4–5. A true flag means the other offering is also a sin offering, such as that of Naḥshon. Rav reports it in the name of Mavog, who has no catalog entry. The first flag marks a meal offering and the second a wrong intent. -/
namespace Talmud.OneLawForSinOfferings
open Catalog

def paragraph4 : List String := ["אמר", "רב", "משמיה", "דמבוג", "חטאת", "ששחטה", "לשום", "חטאת", "נחשון", "כשירה", "דאמר", "קרא", "(ויקרא", "ו,", "יח)", "זאת", "תורת", "החטאת", "תורה", "אחת", "לכל", "החטאות"]
def paragraph5 : List String := ["יתיב", "רבא", "וקאמר", "לה", "להא", "שמעתא", "איתיביה", "רב", "משרשיא", "לרבא", "רבי", "שמעון", "אומר", "כל", "המנחות", "שנקמצו", "שלא", "לשמן", "כשירות", "ועלו", "לבעלים", "לשום", "חובה"]

def words : List String := paragraph4 ++ paragraph5
abbrev valid (bothSinOfferings : Bool) := bothSinOfferings
abbrev creditsOwner (mealOffering wrongIntent : Bool) := mealOffering || !wrongIntent

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "משמיה"]) else
  if p = «nachshon-ben-aminadav» then decide ((words.drop 8).take 1 = ["נחשון"]) else
  if p = «rava» then decide ((words.drop 23).take 1 = ["רבא"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 30).take 1 = ["משרשיא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 33).take 1 = ["שמעון"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «nachshon-ben-aminadav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 4 = ["תורה", "אחת", "לכל", "החטאות"]) ∧
    (valid b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «nachshon-ben-aminadav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 35).take 10 = ["כל", "המנחות", "שנקמצו", "שלא", "לשמן", "כשירות", "ועלו", "לבעלים", "לשום", "חובה"]) ∧
    (creditsOwner true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OneLawForSinOfferings
