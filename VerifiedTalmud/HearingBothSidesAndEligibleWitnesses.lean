import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 31a:11, 31a:15. Pair the warning to the judge with the next direction to the litigant and Rav Kahana’s formulation. While the other side is absent neither initiating the presentation nor receiving it passes the joint test. Rav Pappa’s illustration of Torah disqualification leaves the rabbinic case open. Rav Aḥa bar Yaakov’s illustration includes it. The difference is visible only for a player who is not a king. -/
namespace Talmud.HearingBothSidesAndEligibleWitnesses
open Catalog

def paragraph11 : List String := ["מנין", "לדיין", "שלא", "ישמע", "דברי", "בעל", "דין", "(חבירו)", "קודם", "שיבא", "בעל", "דין", "חבירו", "ת\"ל", "מדבר", "שקר", "תרחק"]
def paragraph15 : List String := ["מ\"ד", "משחק", "בקוביא", "כל", "שכן", "מלך", "ומ\"ד", "מלך", "אבל", "משחק", "בקוביא", "מדאורייתא", "מחזא", "חזי", "ורבנן", "הוא", "דפסלוהו:"]
def context31ap12 : List String := ["מנין", "לבעל", "דין", "שלא", "יטעים", "דבריו", "לדיין", "קודם", "שיבא", "בעל", "דין", "חבירו", "ת\"ל", "מדבר", "שקר", "תרחק", "רב", "כהנא", "מתני", "(שמות", "כ,", "ז)", "מלא", "תשא", "לא", "תשיא"]
def context31ap14 : List String := ["אינה", "נוהגת", "אלא", "בראוין", "להעיד", "כו':", "לאפוקי", "מאי", "אמר", "רב", "פפא", "לאפוקי", "מלך", "ורב", "אחא", "בר", "יעקב", "אמר", "לאפוקי", "משחק", "בקוביא"]
def words : List String := paragraph11 ++ paragraph15

def barred (present speak hear : Bool) := !present && (speak || hear)
def excluded (strict king dice : Bool) := king || (strict && dice)

def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context31ap12.drop 16).take 2 = ["רב", "כהנא"]) else
  if p = «rav-pappa» then decide ((context31ap14.drop 8).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-aha-b-yaakov» then decide ((context31ap14.drop 13).take 4 = ["ורב", "אחא", "בר", "יעקב"]) else
  false

theorem bothRoles (s h : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     (context31ap12.drop 3).take 4 = ["שלא", "יטעים", "דבריו", "לדיין"] ∧
     (words.drop 2).take 11 = ["שלא", "ישמע", "דברי", "בעל", "דין", "(חבירו)", "קודם", "שיבא", "בעל", "דין", "חבירו"]) ∧
    (barred false s h = false ↔ s = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem oneWayInclusion (k d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 17).take 6 = ["מ\"ד", "משחק", "בקוביא", "כל", "שכן", "מלך"] ∧
     (words.drop 31).take 3 = ["ורבנן", "הוא", "דפסלוהו:"]) ∧
    (excluded true k d ≠ excluded false k d ↔ d = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases d <;> decide

end Talmud.HearingBothSidesAndEligibleWitnesses
