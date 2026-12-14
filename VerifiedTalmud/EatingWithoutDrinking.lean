import VerifiedTalmud.Catalog
/-! 41a:6. The flags mark drinking after the meal and walking four cubits. Heat drives out heat. -/
namespace Talmud.EatingWithoutDrinking
open Catalog

def words : List String := ["בשלמא", "הביאו", "נתר", "הביאו", "מסרק", "קמ\"ל", "דברים", "של", "חול", "מותר", "לאומרם", "בלשון", "קדש", "פתחו", "פומייכו", "ואפיקו", "הבלא", "נמי", "כדשמואל", "דאמר", "שמואל", "הבלא", "מפיק", "הבלא", "אלא", "אשתו", "מיא", "דבי", "באני", "מאי", "מעליותא", "דתניא", "אכל", "ולא", "שתה", "אכילתו", "דם", "וזהו", "תחילת", "חולי", "מעיים", "אכל", "ולא", "הלך", "ד'", "אמות", "אכילתו", "מרקבת", "וזהו", "תחילת", "ריח", "רע", "הנצרך.", "לנקביו", "ואכל", "דומה", "לתנור", "שהסיקוהו", "ע\"ג", "אפרו", "וזהו", "תחילת", "ריח", "זוהמא", "רחץ", "בחמין", "ולא", "שתה", "מהן", "דומה", "לתנור", "שהסיקוהו", "מבחוץ", "ולא", "הסיקוהו", "מבפנים", "רחץ", "בחמין", "ולא", "נשתטף", "בצונן", "דומה", "לברזל", "שהכניסוהו", "לאור", "ולא", "הכניסוהו", "לצונן", "רחץ", "ולא", "סך", "דומה", "למים", "ע\"ג", "חבית:"]

abbrev sound (drank walked : Bool) := drank && walked
abbrev expels (heat : Bool) := heat

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["שמואל"]) else
  false

theorem textualCase (d w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 5 = ["אכל", "ולא", "שתה", "אכילתו", "דם"]) ∧
    (sound d w = true ↔ d = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

theorem consequence (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 5 = ["דאמר", "שמואל", "הבלא", "מפיק", "הבלא"]) ∧
    (expels h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.EatingWithoutDrinking
