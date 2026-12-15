import VerifiedTalmud.Catalog
/-! 95b:15–16. The first flag marks that a verse is written, the second that its words seem disrespectful to God. Without the verse such words could not be said; Rabbi Abbahu says them only because they are written. The first flag marks that he must face the kings of east and west, the second that he killed their sons. Having done so, he says he himself sits in that same fear. -/
namespace Talmud.HiredRazorBeyondTheRiver
open Catalog

def paragraph15 : List String := ["אמר", "רבי", "אבהו", "אלמלא", "מקרא", "כתוב", "אי", "אפשר", "לאמרו", "דכתיב", "(ישעיהו", "ז,", "כ)", "ביום", "ההוא", "יגלח", "ה'", "בתער", "השכירה", "בעברי", "נהר", "במלך", "אשור", "את", "הראש", "ושער", "הרגלים", "וגם", "את", "הזקן", "תספה"]
def paragraph16 : List String := ["אתא", "קודשא", "בריך", "הוא", "ואדמי", "ליה", "כגברא", "סבא", "א\"ל", "כי", "אזלת", "לגבי", "מלכי", "מזרח", "ומערב", "דאייתיתינהו", "לבנייהו", "וקטלתינהו", "מאי", "אמרת", "להו", "אמר", "להו", "ההוא", "גברא", "בההוא", "פחדא", "נמי", "יתיב", "אמר", "ליה", "היכי", "נעביד", "א\"ל", "זיל"]

def words : List String := paragraph15 ++ paragraph16
abbrev sayable (written blasphemous : Bool) : Bool := written || !blasphemous
abbrev afraid (facesKings killedTheirSons : Bool) : Bool := facesKings && killedTheirSons

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 6).take 3 = ["אי", "אפשר", "לאמרו"]) ∧
    (sayable w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 54).take 6 = ["ההוא", "גברא", "בההוא", "פחדא", "נמי", "יתיב"]) ∧
    (afraid true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.HiredRazorBeyondTheRiver
