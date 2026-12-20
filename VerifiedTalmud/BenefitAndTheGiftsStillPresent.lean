import VerifiedTalmud.Catalog
/-! 131a:3, 131a:4–5, 131a:6–7. Keep two grounds for distinguishing cases from the destruction of a gift. With the grain gone, it is the benefit of debt payment that matters. Do not infer general compensation from this tithing obligation. The gift is present and must be handed over in either form of sale. Only the deduction from the price depends on purchase by weight. Number the nine entries in order from teruma through the fifth. Give each transferable status as in the examples of purchase and debt payment. A model with all nine so usable and no claim for a destroyed gift suffices to block the proposed implication. -/
namespace Talmud.BenefitAndTheGiftsStillPresent
open Catalog

def paragraph3 : List String := ["שאני", "התם", "דקא", "משתרשי", "ליה"]
def paragraph4 : List String := ["תא", "שמע", "אמר", "לו", "מכור", "לי", "בני", "מעיה", "של", "פרה", "והיה", "בהן", "מתנות", "כהונה", "נותנן", "לכהן", "ואינו", "מנכה", "לו", "מן", "הדמים", "לקח", "הימנו", "במשקל", "נותנן", "לכהן", "ומנכה", "לו", "מן", "הדמים"]
def paragraph5 : List String := ["אמאי", "ליהוי", "כמזיק", "מתנות", "כהונה", "או", "שאכלן", "שאני", "התם", "דאיתנהו", "בעיניהו"]
def paragraph6 : List String := ["ת\"ש", "תשעה", "נכסי", "כהן", "תרומה", "ותרומת", "מעשר", "וחלה", "ראשית", "הגז", "ומתנות", "והדמאי", "והבכורים", "והקרן", "והחומש"]
def paragraph7 : List String := ["למאי", "לאו", "להוציאן", "בדיינין", "לא", "לכדתנן", "למה", "אמרו", "נכסי", "כהן", "שקונה", "בהן", "עבדים", "וקרקעות", "ובהמה", "טמאה", "ובעל", "חוב", "נוטלן", "בחובו", "ואשה", "בכתובתה", "וספר", "תורה"]
def context131ap2 : List String := ["תא", "שמע", "הרי", "שאנסו", "בית", "המלך", "גרנו", "אם", "בחובו", "חייב", "לעשר", "אם", "באנפרות", "פטור", "מלעשר"]
def context130bp3 : List String := ["גופא", "אמר", "רב", "חסדא", "המזיק", "מתנות", "כהונה", "או", "שאכלן", "פטור", "מלשלם", "מאי", "טעמא", "איבעית", "אימא", "דכתיב", "זה", "ואיבעית", "אימא", "משום", "דהו\"ל", "ממון", "שאין", "לו", "תובעים"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7

def exceptions (debt presentGift : Bool) := debt || presentGift
def sale (existsGift byWeight : Bool) := (existsGift, existsGift && byWeight)
def priestAssets := [0,1,2,3,4,5,6,7,8]
def rights (owned collectible : Bool) := (owned, owned && collectible)

theorem debt (d : Bool) :
    ((context131ap2.drop 7).take 8 = ["אם", "בחובו", "חייב", "לעשר", "אם", "באנפרות", "פטור", "מלעשר"] ∧
     (context130bp3.drop 4).take 7 = ["המזיק", "מתנות", "כהונה", "או", "שאכלן", "פטור", "מלשלם"] ∧
     (words.drop 0).take 5 = ["שאני", "התם", "דקא", "משתרשי", "ליה"]) ∧
    ((exceptions d false = true ↔ d = true) ∧ exceptions false true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem price (w e : Bool) :
    ((words.drop 26).take 9 = ["לקח", "הימנו", "במשקל", "נותנן", "לכהן", "ומנכה", "לו", "מן", "הדמים"] ∧
     (words.drop 42).take 4 = ["שאני", "התם", "דאיתנהו", "בעיניהו"]) ∧
    (sale true w = (true,w) ∧ (sale e true ≠ sale e false ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> decide

theorem ownership :
    ((context130bp3.drop 4).take 7 = ["המזיק", "מתנות", "כהונה", "או", "שאכלן", "פטור", "מלשלם"] ∧
     (words.drop 47).take 3 = ["תשעה", "נכסי", "כהן"] ∧
     (words.drop 62).take 4 = ["לאו", "להוציאן", "בדיינין", "לא"] ∧
     (words.drop 77).take 4 = ["ובעל", "חוב", "נוטלן", "בחובו"]) ∧
    (priestAssets.length = 9 ∧ (priestAssets.map (fun _ => rights true false)) = List.replicate 9 (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenefitAndTheGiftsStillPresent
