import VerifiedTalmud.Catalog
/-! 117b:7. Assume with Rabba that the omission means no nazirite peace offering there. In the revised report of Shmuel only the Rabbis exclude it. In the first report neither party does. Compare Rabbi Meir with the Rabbis across two pairs, burnt and peace offerings on one side and sin and guilt offerings on the other. The revision switches which pair is disputed. -/
namespace Talmud.TheOmittedNaziriteForeleg
open Catalog

def words : List String := ["אי", "אמרת", "בשלמא", "בעולה", "ושלמים", "פליגי", "הא", "מני", "רבנן", "היא", "אלא", "אי", "אמרת", "בחטאת", "ואשם", "פליגי", "הא", "מני"]

def context117bp2 : List String := ["מאי", "טעמא", "דר\"מ", "דאמר", "קרא", "(דברים", "יב,", "ח)", "לא", "תעשון", "ככל", "אשר", "אנחנו", "עושים", "פה", "היום"]
def context117bp5 : List String := ["אמר", "שמואל", "מחלוקת", "בחטאת", "ואשם", "אבל", "בעולות", "ושלמים", "דברי", "הכל", "ישרות", "נינהו", "וקרבי"]
def context117bp6 : List String := ["מותיב", "רבה", "חזה", "ושוק", "ותרומת", "לחמי", "תודה", "נוהגין", "בבמה", "גדולה", "ואין", "נוהגין", "בבמה", "קטנה", "ואילו", "הזרוע", "בשלה", "שיירה"]
def context117bp8 : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "אמר", "שמואל", "מחלוקת", "בעולה", "ושלמים", "אבל", "בחטאת", "ואשם", "דברי", "הכל", "חובות", "נינהו", "ולא", "קרבי"]
def privateAltar (revised meir peaceGroup : Bool) :=
  if revised then peaceGroup && meir else peaceGroup || meir
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context117bp2.drop 0).take 3 = ["מאי", "טעמא", "דר\"מ"]) else
  if p = «shmuel-(amora)» then decide ((context117bp5.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbah-b-nachmani» then decide ((context117bp6.drop 0).take 2 = ["מותיב", "רבה"]) else
  false

theorem textualCase (revised meir : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 7 = ["בעולה", "ושלמים", "פליגי", "הא", "מני", "רבנן", "היא"]) ∧
    (((context117bp5.drop 5).take 8 = ["אבל", "בעולות", "ושלמים", "דברי", "הכל", "ישרות", "נינהו", "וקרבי"] ∧ (context117bp6.drop 14).take 4 = ["ואילו", "הזרוע", "בשלה", "שיירה"] ∧ (context117bp8.drop 7).take 12 = ["מחלוקת", "בעולה", "ושלמים", "אבל", "בחטאת", "ואשם", "דברי", "הכל", "חובות", "נינהו", "ולא", "קרבי"]) ∧ (privateAltar revised meir true = false ↔ revised = true ∧ meir = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases revised <;> cases meir <;> decide

theorem consequence (revised peaceGroup : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 10).take 8 = ["אלא", "אי", "אמרת", "בחטאת", "ואשם", "פליגי", "הא", "מני"]) ∧
    (((context117bp5.drop 5).take 8 = ["אבל", "בעולות", "ושלמים", "דברי", "הכל", "ישרות", "נינהו", "וקרבי"] ∧ (context117bp6.drop 14).take 4 = ["ואילו", "הזרוע", "בשלה", "שיירה"] ∧ (context117bp8.drop 7).take 12 = ["מחלוקת", "בעולה", "ושלמים", "אבל", "בחטאת", "ואשם", "דברי", "הכל", "חובות", "נינהו", "ולא", "קרבי"]) ∧ (privateAltar revised false peaceGroup ≠ privateAltar revised true peaceGroup ↔ revised = peaceGroup)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases revised <;> cases peaceGroup <;> decide

end Talmud.TheOmittedNaziriteForeleg
