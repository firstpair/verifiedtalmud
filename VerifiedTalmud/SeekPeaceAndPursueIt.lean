import VerifiedTalmud.Catalog
/-! 109a:19. Bar Kappara counts bringing about peace among three things to cling to at 109a:18. Rabbi Abbahu ties pursuit to pursuit at 109b:1. The verse adds pursuit to seeking. -/
namespace Talmud.SeekPeaceAndPursueIt
open Catalog

def words : List String := ["בהבאת", "שלום", "דכתיב", "(תהלים", "לד,", "טו)", "בקש", "שלום", "ורדפהו"]

def context109ap18 : List String := ["גופא", "תני", "בר", "קפרא", "לעולם", "ידבק", "אדם", "בשלשה", "דברים", "בחליצה", "כאבא", "שאול", "דתניא", "אבא", "שאול", "אומר", "הכונס", "את", "יבמתו", "לשם", "נוי", "לשם", "אישות", "לשם", "דבר", "אחר", "כאילו", "פוגע", "בערוה", "וקרוב", "בעיני", "להיות", "הולד", "ממזר"]
def context109bp1 : List String := ["ואמר", "רבי", "אבהו", "אתיא", "רדיפה", "רדיפה", "כתיב", "הכא", "(תהלים", "לד,", "טו)", "בקש", "שלום", "ורדפהו", "וכתיב", "התם", "(משלי", "כא,", "כא)", "רודף", "צדקה", "וחסד", "ימצא", "חיים", "צדקה", "וכבוד:", "בהפרת", "נדרים", "כרבי", "נתן", "דתניא", "רבי", "נתן", "אומר", "הנודר", "כאילו", "בנה", "במה", "והמקיימו", "כאילו", "הקריב", "עליה", "קרבן"]
abbrev fulfills2179 (sought pursued : Bool) := sought && pursued
def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((context109ap18.drop 2).take 2 = ["בר", "קפרא"]) else
  if p = «rabbi-abahu» then decide ((context109bp1.drop 1).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 6).take 3 = ["בקש", "שלום", "ורדפהו"]) ∧
    (fulfills2179 s p = true ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence  :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 3 = ["בהבאת", "שלום", "דכתיב"]) ∧
    (fulfills2179 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeekPeaceAndPursueIt
