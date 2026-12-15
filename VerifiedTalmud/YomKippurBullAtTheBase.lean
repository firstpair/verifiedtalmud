import VerifiedTalmud.Catalog
/-! 52a:8–10. First flag: the blood enters the inner sanctum; second: the base is required for an offering whose blood does not enter. Rabbi learns from the verse that the Yom Kippur bull’s remaining blood goes to the base, as Rav Pappa held. The model treats an offering whose blood stays outside as requiring the base in any case. Each argues a fortiori: if an offering whose blood does not enter requires the base, an offering whose blood must enter surely does. For an inner offering the rule rests on that inference. -/
namespace Talmud.YomKippurBullAtTheBase
open Catalog

def paragraph8 : List String := ["תניא", "כוותיה", "דרב", "פפא", "(ויקרא", "ד,", "ז)", "ואת", "כל", "(הדם)", "[הפר]", "ישפך", "מה", "ת\"ל", "הפר", "לימד", "על", "פר", "יום", "הכיפורים", "שטעון", "מתן", "דמים", "ליסוד", "דברי", "רבי"]
def paragraph9 : List String := ["אמר", "רבי", "ישמעאל", "קל", "וחומר", "ומה", "אם", "מי", "שאין", "נכנס", "דמו", "לפנים", "חובה", "טעון", "יסוד", "מי", "שנכנס", "דמו", "לפנים", "חובה", "אינו", "דין", "שטעון", "יסוד"]
def paragraph10 : List String := ["אמר", "רבי", "עקיבא", "ומה", "מי", "שאין", "דמו", "נכנס", "לפני", "ולפנים", "בין", "לחובה", "בין", "למצוה", "טעון", "יסוד", "מי", "שנכנס", "דמו", "חובה", "לפני", "ולפנים", "אינו", "דין", "שטעון", "יסוד"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev requiresBase (entersInside lesserRequires : Bool) : Bool := !entersInside || lesserRequires

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["דרב", "פפא"]) else
  if p = «rabi» then decide ((words.drop 24).take 2 = ["דברי", "רבי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 26).take 3 = ["אמר", "רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 50).take 3 = ["אמר", "רבי", "עקיבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 9 = ["לימד", "על", "פר", "יום", "הכיפורים", "שטעון", "מתן", "דמים", "ליסוד"]) ∧
    (requiresBase false l = true ∧ requiresBase true true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 41).take 9 = ["מי", "שנכנס", "דמו", "לפנים", "חובה", "אינו", "דין", "שטעון", "יסוד"]) ∧
    (requiresBase true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.YomKippurBullAtTheBase
