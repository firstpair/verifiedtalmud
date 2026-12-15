import VerifiedTalmud.Catalog
/-! 92b:12–14. t counts miracles known by tradition and v those from a verse. The baraita counts six that day, among them Ezekiel’s revival of the dead in the valley of Dura. Same counts. All are tradition except the burning of the four kingdoms, which comes from a verse. Rabbi Yitzḥak (paragraph 12) speaks of that wicked king. -/
namespace Talmud.SixMiraclesOnThatDay
open Catalog

def paragraph12 : List String := ["א\"ר", "יצחק", "יוצק", "זהב", "רותח", "לתוך", "פיו", "של", "אותו", "רשע", "שאילמלא", "(לא)", "בא", "מלאך", "וסטרו", "על", "פיו", "ביקש", "לגנות", "כל", "שירות", "ותושבחות", "שאמר", "דוד", "בספר", "תהלים"]
def paragraph13 : List String := ["ת\"ר", "ששה", "נסים", "נעשו", "באותו", "היום", "ואלו", "הן", "צף", "הכבשן", "ונפרץ", "הכבשן", "והומק", "סודו", "ונהפך", "צלם", "על", "פניו", "ונשרפו", "ארבע", "מלכיות", "והחייה", "יחזקאל", "את", "המתים", "בבקעת", "דורא"]
def paragraph14 : List String := ["וכולהו", "גמרא", "וארבע", "מלכיות", "קרא", "דכתיב", "(דניאל", "ג,", "ב)", "ונבוכדנצר", "מלכא", "שלח", "למכנש", "לאחשדרפניא", "סגניא", "ופחוותא", "אדרגזריא", "גדבריא", "דתבריא", "תפתיא", "וכל", "שלטוני", "מדינתא", "וגו'", "וכתיב", "איתי", "גוברין", "יהודאין", "וכתיב", "ומתכנשין", "אחשדרפניא", "סגניא", "ופחוותא", "והדברי", "מלכא", "חזיין", "לגבריא", "אלך", "וגו'"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev miracles (fromTradition fromVerse : Nat) : Nat := fromTradition + fromVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 1 = ["יצחק"]) else
  if p = «ezekiel» then decide ((words.drop 48).take 1 = ["יחזקאל"]) else
  false

theorem textualCase (t v : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 27).take 5 = ["ששה", "נסים", "נעשו", "באותו", "היום"]) ∧
    (miracles t v = 6 → v = 1 → t = 5) := by
  refine ⟨by decide, ?_⟩
  unfold miracles
  omega

theorem consequence (t : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 53).take 5 = ["וכולהו", "גמרא", "וארבע", "מלכיות", "קרא"]) ∧
    (t = 5 → miracles t 1 = 6) := by
  refine ⟨by decide, ?_⟩
  unfold miracles
  omega

end Talmud.SixMiraclesOnThatDay
