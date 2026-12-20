import VerifiedTalmud.Catalog
/-! 82b:6–7, 82b:8, 82b:9–11. The teaching of the school of Rabba bar Avuha derives delay even for piggul from leftover meat. Test how a one-time directive can mask a standing requirement while leaving subsequent cases unchanged. For a sin-offering already subject to burning, compare performance anywhere with burning in the required sacred area. Contrast defects peculiar to sacred offerings with impurity, which also affects ordinary meat. Test the work done by the express burning provision in ruling out the proposed exception. -/
namespace Talmud.DelayPlaceAndModeOfDisposal
open Catalog

def paragraph6 : List String := ["יליף", "עון", "עון", "מנותר"]
def paragraph7 : List String := ["ונילף", "עון", "עון", "מחטאת", "דאהרן", "אמר", "לך", "חטאת", "דאהרן", "כי", "האי", "גוונא", "נמי", "עיבור", "צורה", "לדורות", "בעיא", "והתם", "הוראת", "שעה", "היתה"]
def paragraph8 : List String := ["השתא", "דאמרינן", "כל", "פסולי", "דקדש", "בשריפה", "לא", "שנא", "דקדשי", "קדשים", "ולא", "שנא", "קדשים", "קלים", "גמרא", "גמירי", "לה", "בקדש", "באש", "תשרף", "למה", "לי", "ההוא", "מבעי", "ליה", "ששריפתה", "בקדש"]
def paragraph9 : List String := ["(ויקרא", "ז,", "יט)", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל", "באש", "ישרף", "למה", "לי"]
def paragraph10 : List String := ["ההוא", "לגופיה", "איצטריך", "סד\"א", "כל", "פסולי", "דקדש", "כגון", "לן", "דמה", "ונשפך", "דמה", "ויצא", "דמה", "ונשחטה", "בלילה", "דבשריפה", "דליתנהו", "בחולין"]
def paragraph11 : List String := ["אבל", "נטמא", "דבחולין", "נמי", "מפסיל", "אימא", "הואיל", "ואיתעביד", "ביה", "עובדין", "דחול", "אימא", "לא", "תיבעי", "שריפה", "ותיסגי", "ליה", "בקבורה", "קמ\"ל:"]
def context82bp5 : List String := ["ולתנא", "דבי", "רבה", "בר", "אבוה", "דאמר", "אפילו", "פיגול", "טעון", "עיבור", "צורה", "מנא", "לן"]
def context82bp2 : List String := ["נפקא", "לן", "מדר\"ש", "דתניא", "ר\"ש", "אומר", "(ויקרא", "ו,", "כג)", "בקדש", "באש", "תשרף", "לימד", "על", "חטאת", "ששריפתה", "בקודש"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11

def waitForChange (standing exceptional : Bool) := standing && !exceptional
def properlyBurned (burned atSite : Bool) := burned && atSite
def narrow (uniqueToSacred explicitRule : Bool) := uniqueToSacred || explicitRule

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((context82bp5.drop 1).take 4 = ["דבי", "רבה", "בר", "אבוה"]) else
  if p = «aaron» then decide ((words.drop 8).take 1 = ["דאהרן"]) else
  false

theorem exception (w : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «aaron» = true ∧
     (context82bp5.drop 6).take 5 = ["אפילו", "פיגול", "טעון", "עיבור", "צורה"] ∧
     (words.drop 0).take 4 = ["יליף", "עון", "עון", "מנותר"] ∧
     (words.drop 21).take 4 = ["והתם", "הוראת", "שעה", "היתה"]) ∧
    (waitForChange w true ≠ waitForChange w false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem place (b p : Bool) :
    ((context82bp2.drop 12).take 5 = ["לימד", "על", "חטאת", "ששריפתה", "בקודש"] ∧
     (words.drop 48).take 4 = ["מבעי", "ליה", "ששריפתה", "בקדש"]) ∧
    (properlyBurned b p ≠ b ↔ b = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

theorem impurity (u : Bool) :
    ((words.drop 62).take 4 = ["באש", "ישרף", "למה", "לי"] ∧
     (words.drop 83).take 2 = ["דליתנהו", "בחולין"] ∧
     (words.drop 96).take 7 = ["אימא", "לא", "תיבעי", "שריפה", "ותיסגי", "ליה", "בקבורה"]) ∧
    (narrow u true ≠ narrow u false ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.DelayPlaceAndModeOfDisposal
