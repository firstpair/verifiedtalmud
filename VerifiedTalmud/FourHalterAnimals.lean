import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 52a:5. Count the horse, mule, camel and donkey once each. The inference concerns the camel’s nose ring. The other three animals are unaffected. -/
namespace Talmud.FourHalterAnimals
open Catalog

def words : List String := ["א\"ל", "אביי", "אדרבה", "תסתיים", "דשמואל", "הוא", "דאמר", "בין", "לנוי", "בין", "לשמר", "אסור", "דאמר", "רב", "יהודה", "אמר", "שמואל", "מחליפין", "לפני", "רבי", "של", "זו", "בזו", "מהו", "אמר", "לפניו", "ר'", "ישמעאל", "בר'", "יוסי", "כך", "אמר", "אבא", "ד'", "בהמות", "יוצאות", "באפסר", "הסוס", "הפרד", "והגמל", "והחמור", "לאו", "למעוטי", "גמל", "בחטם", "סמי", "הא", "מקמי", "הא"]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["דשמואל"]) else
  if p = «rabi» then decide ((words.drop 18).take 2 = ["לפני", "רבי"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 27).take 1 = ["ישמעאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 29).take 4 = ["יוסי", "כך", "אמר", "אבא"]) else
  false

theorem textualCase (h m c d : Nat) :
    (participant «rabbi-yose-b-chalafta» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 37).take 4 = ["הסוס", "הפרד", "והגמל", "והחמור"]) ∧
    (h = 1 → m = 1 → c = 1 → d = 1 → h + m + c + d = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n c : Nat) :
    (participant «rabbi-yose-b-chalafta» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 41).take 4 = ["לאו", "למעוטי", "גמל", "בחטם"]) ∧
    (n = 4 → c = 1 → n - c = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourHalterAnimals
