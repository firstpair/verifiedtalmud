import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36a:11, 36a:12, 36a:13. Read Rabbi Zeira’s answer to the objection based on Rabbi Elazar. If timely registration were required of minors, a late allocation could not supply it. Test just this timing condition. Model the race as encouragement. Compare using arrival as registration with dispensing with a registration requirement for these minors. The new topic asks about a contributor using his own produce for another. Compare counting only the benefit with also respecting the owner’s interest in doing the mitzva. This leaves the dilemma open. -/
namespace Talmud.TheFirstChildToReachJerusalem
open Catalog

def paragraph11 : List String := ["וממאי", "מדתנן", "(משנה", "פסחים", "ח,", "ג)", "האומר", "לבניו", "הריני", "שוחט", "את", "הפסח", "על", "מי", "שיעלה", "מכם", "ראשון", "לירושלים", "כיון", "שהכניס", "ראשון", "ראשו", "ורובו", "זכה", "בחלקו", "ומזכה", "את", "אחיו", "עמו", "ואי", "אמרת", "שה", "לבית", "דאורייתא", "על", "בישרא", "קאי", "ומזכי", "להו"]
def paragraph12 : List String := ["אלא", "למה", "להו", "דאמר", "להון", "אבוהון", "כדי", "לזרזן", "במצות", "תניא", "נמי", "הכי", "מעשה", "היה", "וקדמו", "בנות", "לבנים", "ונמצאו", "בנות", "זריזות", "ובנים", "שפלים:"]
def paragraph13 : List String := ["ותורם", "את", "תרומותיו", "כו':"]
def context36ap10 : List String := ["אמר", "רבי", "זירא", "שה", "לבית", "אבות", "(שמות", "יב,", "ג)", "לאו", "דאורייתא"]
def context36ap9 : List String := ["אלא", "מעתה", "יביא", "אדם", "פסח", "על", "חבירו", "שכן", "אדם", "מביא", "על", "בניו", "ועל", "בנותיו", "הקטנים", "אלמה", "אמר", "רבי", "אלעזר", "הפריש", "פסח", "על", "חבירו", "לא", "עשה", "כלום"]
def context36bp1 : List String := ["איבעיא", "להו", "התורם", "משלו", "על", "של", "חבירו", "צריך", "דעתו", "או", "לא", "מי", "אמרינן", "כיון", "דזכות", "הוא", "לו", "לא", "צריך", "דעת", "או", "דלמא", "מצוה", "דיליה", "היא", "וניחא", "ליה", "למיעבדיה"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph13

def admissible (registeredBySlaughter required : Bool) := registeredBySlaughter || !required
def beneficiary (advantage personalChoice : Bool) := advantage && !personalChoice

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context36ap10.drop 0).take 3 = ["אמר", "רבי", "זירא"]) else
  if p = «rabbi-elazar-unspecified-bavli» then decide ((context36ap9.drop 16).take 3 = ["אמר", "רבי", "אלעזר"]) else
  false

theorem late (r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-unspecified-bavli» = true ∧
     (words.drop 29).take 10 = ["ואי", "אמרת", "שה", "לבית", "דאורייתא", "על", "בישרא", "קאי", "ומזכי", "להו"]) ∧
    (admissible false r ≠ admissible true r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem incentive (early : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 45).take 3 = ["כדי", "לזרזן", "במצות"] ∧
     (words.drop 53).take 3 = ["וקדמו", "בנות", "לבנים"]) ∧
    (admissible early true ≠ admissible early false ↔ early = false) := by
  refine ⟨by decide, ?_⟩
  cases early <;> decide

theorem teruma (a p : Bool) :
    ((context36bp1.drop 13).take 7 = ["כיון", "דזכות", "הוא", "לו", "לא", "צריך", "דעת"] ∧
     (context36bp1.drop 22).take 6 = ["מצוה", "דיליה", "היא", "וניחא", "ליה", "למיעבדיה"] ∧
     (words.drop 61).take 4 = ["ותורם", "את", "תרומותיו", "כו':"]) ∧
    (beneficiary a p ≠ a ↔ a = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

end Talmud.TheFirstChildToReachJerusalem
