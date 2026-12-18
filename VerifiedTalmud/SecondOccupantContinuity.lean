import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 107a:1. Rav’s permission is tested by Rav Nahman bar Yitzhak through a second occupant who maintains the existing state.
MODEL: Use ordered times for onset, overlap and departure, with the second presence continuing after departure. Test only continuous prior coverage.
-/
namespace Talmud.SecondOccupantContinuity
open Catalog

def test (v w : Person) (a b c : Nat) := v=«rav» ∧ w=«rav-nahman-b-yitzhak» ∧ (a≤b ∧ b≤c)

def attribution1 : List String := ["גמ׳", "אמר", "רבי", "אבא", "אמר", "רב", "חייא", "בר", "אשי", "אמר", "רב", "נכנסה", "לו", "צפור", "תחת", "כנפיו", "יושב", "ומשמרו", "עד", "שתחשך", "מתיב", "רב", "נחמן", "בר", "יצחק", "ישב", "הראשון", "על", "הפתח", "ומלאהו", "ובא", "השני", "וישב", "בצדו", "אף", "על", "פי", "שעמד", "הראשון", "והלך", "לו", "הראשון", "חייב", "והשני", "פטור", "מאי", "לאו", "פטור", "אבל", "אסור", "לא", "פטור", "ומותר", "הכי", "נמי", "מסתברא", "מדקתני", "סיפא", "למה", "זה", "דומה", "לנועל", "את", "ביתו", "לשומרו", "ונמצא", "צבי", "שמור", "בתוכו", "מכלל", "דפטור", "ומותר", "ש\"מ"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution1.drop 2).take 2 = ["רבי", "אבא"]) else
  if p = «rav-chiya-b-ashi» then decide ((attribution1.drop 5).take 4 = ["רב", "חייא", "בר", "אשי"]) else
  false

theorem criterion (a b c : Nat) (h : test «rav» «rav-nahman-b-yitzhak» a b c) :
    (participant «rabbi-abba» = true ∧
     participant «rav-chiya-b-ashi» = true) ∧
    (b-a+(c-b)=c-a ∧ b-a≤c-a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (a b c k : Nat) (q : test «rav» «rav-nahman-b-yitzhak» a b c) :
    (participant «rabbi-abba» = true ∧
     participant «rav-chiya-b-ashi» = true) ∧
    (test «rav» «rav-nahman-b-yitzhak» a (b+k) c ↔ k≤c-b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.SecondOccupantContinuity
