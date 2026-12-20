import VerifiedTalmud.Catalog
import VerifiedTalmud.StringenciesBeforeTheFinalBath
/-! 22b:11, 22b:14, 22b:18. Compare the two mutually exclusive reports. Denial of the preliminary event differs from allowing that event while denying a later defect. This illustrates Rava’s distinction about nested vessels in the preceding exchange with Abaye. In the liquid contamination case compare separate regions to one whole vessel. Inside contact already suffices. The added stringency matters exactly for outside contact alone. Use Rav Naḥman’s suggestion and Rabba bar Avuh’s six plus five division. Ordinary food kept to the sacred standard falls in the first six for the vessel rule, even though it remains outside the final five. -/
namespace Talmud.TwoClaimsAboutFruitAndVessels
open Catalog

def paragraph11 : List String := ["והתניא", "נאמן", "עם", "הארץ", "לומר", "פירות", "לא", "הוכשרו", "אבל", "אינו", "נאמן", "לומר", "פירות", "הוכשרו", "אבל", "לא", "נטמאו"]
def paragraph14 : List String := ["אחורים", "ותוך:", "מאי", "אחורים", "ותוך"]
def paragraph18 : List String := ["דלמא", "לחולין", "שנעשו", "על", "טהרת", "הקודש", "קאמרת"]
def context22bp10 : List String := ["אמר", "אביי", "ל\"ק", "הא", "בגופו", "הא", "בכליו", "רבא", "אמר", "אידי", "ואידי", "בכליו", "ולא", "קשיא", "הא", "דאמר", "מעולם", "לא", "הטבלתי", "כלי", "בתוך", "כלי", "והא", "דאמר", "הטבלתי", "אבל", "לא", "הטבלתי", "בכלי", "שאין", "בפיו", "כשפופרת", "הנוד"]
def context22bp17 : List String := ["תני", "רב", "ביבי", "קמיה", "דר\"נ", "כל", "הכלים", "אין", "להם", "אחורים", "ותוך", "אחד", "קדשי", "המקדש", "ואחד", "קדשי", "הגבול", "א\"ל", "קדשי", "הגבול", "מאי", "נינהו", "תרומה", "והתנן", "אחורים", "ותוך", "ובית", "הצביטה", "לתרומה"]
def context22bp19 : List String := ["אדכרתן", "מילתא", "דאמר", "רבה", "בר", "אבוה", "אחת", "עשרה", "מעלות", "שנו", "כאן", "שש", "ראשונות", "בין", "לקודש", "בין", "לחולין", "שנעשו", "על", "טהרת", "הקודש", "אחרונות", "לקודש", "אבל", "לא", "לחולין", "שנעשו", "על", "טהרת", "הקודש:"]
def context22bp15 : List String := ["כדתנן", "כלי", "שנטמא", "אחוריו", "במשקין", "אחוריו", "טמאין", "תוכו", "אוגנו", "אזנו", "וידיו", "טהורין", "נטמא", "תוכו", "כולו", "טמא:"]
def words : List String := paragraph11 ++ paragraph14 ++ paragraph18

open StringenciesBeforeTheFinalBath StringenciesBeforeTheFinalBath.Caution
def credible (deniesEvent deniesDefect : Bool) := deniesEvent && !deniesDefect
def interior (inside outside stringent : Bool) := inside || (outside && stringent)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context22bp10.drop 7).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((context22bp10.drop 1).take 1 = ["אביי"]) else
  if p = «rav-bivi» then decide ((context22bp17.drop 1).take 2 = ["רב", "ביבי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context22bp17.drop 4).take 1 = ["דר\"נ"]) else
  if p = «rabbah-b-avuha» then decide ((context22bp19.drop 3).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem testimony (first : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 1).take 7 = ["נאמן", "עם", "הארץ", "לומר", "פירות", "לא", "הוכשרו"] ∧
     (words.drop 8).take 9 = ["אבל", "אינו", "נאמן", "לומר", "פירות", "הוכשרו", "אבל", "לא", "נטמאו"]) ∧
    ((credible first (!first) = true ↔ first = true) ∧ credible true false ≠ credible false true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> decide

theorem twoRegions (inside outside : Bool) :
    ((context22bp15.drop 12).take 4 = ["נטמא", "תוכו", "כולו", "טמא:"] ∧
     (words.drop 19).take 3 = ["מאי", "אחורים", "ותוך"]) ∧
    (interior inside outside true ≠ interior inside outside false ↔ inside = false ∧ outside = true) := by
  refine ⟨by decide, ?_⟩
  cases inside <;> cases outside <;> decide

theorem outlying :
    (inPassage «rav-bivi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 22).take 7 = ["דלמא", "לחולין", "שנעשו", "על", "טהרת", "הקודש", "קאמרת"]) ∧
    (listed.idxOf zones < 6 ∧ acts false true zones = true ∧ acts false false zones = false ∧ listed.filter (acts false true) = earlier) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoClaimsAboutFruitAndVessels
