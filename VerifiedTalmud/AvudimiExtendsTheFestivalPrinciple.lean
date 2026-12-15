import VerifiedTalmud.Catalog
/-! 12a:2–4. Treat the three listed items as nonfood uses. The proposed explanation extends permission beyond food preparation for Beit Hillel. Apply the same extension test to the voluntary burnt offering. Check only whether the claimed prohibition survives under this reading. -/
namespace Talmud.AvudimiExtendsTheFestivalPrinciple
open Catalog

def paragraph2 : List String := ["מתני׳", "בית", "שמאי", "אומרים", "אין", "מוציאין", "לא", "את", "הקטן", "ולא", "את", "הלולב", "ולא", "את", "ספר", "תורה", "לרשות", "הרבים", "ובית", "הלל", "מתירין:"]
def paragraph3 : List String := ["גמ׳", "תני", "תנא", "קמיה", "דרבי", "יצחק", "בר", "אבדימי", "השוחט", "עולת", "נדבה", "ביום", "טוב", "לוקה"]
def paragraph4 : List String := ["אמר", "ליה", "דאמר", "לך", "מני", "בית", "שמאי", "היא", "דאמרי", "לא", "אמרינן", "מתוך", "שהותרה", "הוצאה", "לצורך", "הותרה", "נמי", "שלא", "לצורך", "דאי", "בית", "הלל", "הא", "אמרי", "מתוך", "שהותרה", "הוצאה", "לצורך", "הותרה", "נמי", "שלא", "לצורך", "הכא", "נמי", "מתוך", "שהותרה", "שחיטה", "לצורך", "הותרה", "נמי", "שלא", "לצורך"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev allowed (extendsRule food : Bool) := food || extendsRule

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 25).take 4 = ["דרבי", "יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 1).take 5 = ["בית", "שמאי", "אומרים", "אין", "מוציאין"] ∧
     (words.drop 18).take 3 = ["ובית", "הלל", "מתירין:"]) ∧
    (allowed true f ≠ allowed false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 29).take 6 = ["השוחט", "עולת", "נדבה", "ביום", "טוב", "לוקה"] ∧
     (words.drop 40).take 3 = ["בית", "שמאי", "היא"] ∧
     (words.drop 67).take 10 = ["הכא", "נמי", "מתוך", "שהותרה", "שחיטה", "לצורך", "הותרה", "נמי", "שלא", "לצורך"]) ∧
    (allowed e false = false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AvudimiExtendsTheFestivalPrinciple
