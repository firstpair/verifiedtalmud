import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 81b:13. The two reports in the discussion of Rav Asi’s thresholds add one day to every stated age. Comparing the year components gives gaps of three years and one year respectively. The second report gives the girl the same numerical threshold as the first gives the boy. The revisions increase the two stated ages by different amounts. -/
namespace Talmud.TwoAgeReportsInKiddushin
open Catalog

def words : List String := ["הגדילו", "זה", "ישן", "בכסותו", "וכו'", "וכמה", "אמר", "רב", "אדא", "בר", "רב", "עזא", "אמר", "רב", "אסי", "תינוקת", "בת", "תשע", "שנים", "ויום", "אחד", "תינוק", "בן", "שתים", "עשרה", "שנה", "ויום", "אחד", "איכא", "דאמרי", "תינוקת", "בת", "שתים", "עשרה", "שנה", "ויום", "אחד", "תינוק", "בן", "שלש", "עשרה", "ויום", "אחד", "וזה", "וזה", "כדי", "שיהיו", "(יחזקאל", "טז,", "ז)", "שדים", "נכונו", "ושערך", "צמח"]

def ages (firstGirl firstBoy secondGirl secondBoy : Nat) := firstGirl = 9 ∧ firstBoy = 12 ∧ secondGirl = 12 ∧ secondBoy = 13

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 13).take 2 = ["רב", "אסי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-rav-azza» then decide ((words.drop 7).take 5 = ["רב", "אדא", "בר", "רב", "עזא"]) else
  if p = «ezekiel» then decide ((words.drop 47).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (a b c d : Nat) :
    (participant «rav-adda-bar-rav-azza» = true ∧
     participant «ezekiel» = true) ∧
    ((inPassage «rav-assi» = true ∧
     (words.drop 17).take 4 = ["תשע", "שנים", "ויום", "אחד"] ∧
     (words.drop 23).take 5 = ["שתים", "עשרה", "שנה", "ויום", "אחד"] ∧
     (words.drop 39).take 4 = ["שלש", "עשרה", "ויום", "אחד"]) ∧
    (ages a b c d → b-a = 3 ∧ d-c = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold ages
  omega

theorem consequence (a b c d : Nat) :
    (participant «rav-adda-bar-rav-azza» = true ∧
     participant «ezekiel» = true) ∧
    ((inPassage «rav-assi» = true ∧
     (words.drop 28).take 9 = ["איכא", "דאמרי", "תינוקת", "בת", "שתים", "עשרה", "שנה", "ויום", "אחד"] ∧
     (words.drop 21).take 7 = ["תינוק", "בן", "שתים", "עשרה", "שנה", "ויום", "אחד"]) ∧
    (ages a b c d → c = b ∧ c-a = 3 ∧ d-b = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold ages
  omega

end Talmud.TwoAgeReportsInKiddushin
