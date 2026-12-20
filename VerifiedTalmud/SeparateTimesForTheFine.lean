import VerifiedTalmud.Catalog
/-! 73b:11. Model the proposal put to Rav Ḥisda. Index the last instant of exposure to the greater sanction and the instant the fine attaches. Identification of the stages defeats this separation argument. Rav Ḥisda places the cutoff in a prior event. Assume a strict gap between events and that the fine arises in the second one. -/
namespace Talmud.SeparateTimesForTheFine
open Catalog

def words : List String := ["חטא", "אלו", "חייבי", "כריתות:", "ורמינהו", "ואלו", "נערות", "שיש", "להן", "קנס", "הבא", "על", "אחותו"]
def context73bp12 : List String := ["אמרוה", "רבנן", "קמיה", "דרב", "חסדא", "משעת", "העראה", "דפגמה", "איפטר", "לה", "מקטלא", "ממונא", "לא", "משלם", "עד", "גמר", "ביאה"]
def context73bp13 : List String := ["הניחא", "למאן", "דאמר", "העראה", "זו", "נשיקה", "אלא", "למ\"ד", "העראה", "זו", "הכנסת", "עטרה", "מאי", "איכא", "למימר"]
def context73bp14 : List String := ["אלא", "אמר", "רב", "חסדא", "כגון", "שבא", "עליה", "שלא", "כדרכה", "וחזר", "ובא", "עליה", "כדרכה"]


def apart (cutoff due : Nat) := decide (cutoff < due)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context73bp12.drop 2).take 3 = ["קמיה", "דרב", "חסדא"]) else
  false

theorem boundaryForTheProposal (a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     (context73bp12.drop 11).take 6 = ["ממונא", "לא", "משלם", "עד", "גמר", "ביאה"] ∧
     (context73bp13.drop 6).take 6 = ["אלא", "למ\"ד", "העראה", "זו", "הכנסת", "עטרה"] ∧
     (words.drop 0).take 4 = ["חטא", "אלו", "חייבי", "כריתות:"] ∧
     (words.drop 5).take 5 = ["ואלו", "נערות", "שיש", "להן", "קנס"]) ∧
    (a ≤ b → (apart a b = false ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  simp [apart] <;> omega

theorem twoEvents (a b c d : Nat) :
    (inPassage «rav-chisda» = true ∧
     (context73bp14.drop 4).take 9 = ["כגון", "שבא", "עליה", "שלא", "כדרכה", "וחזר", "ובא", "עליה", "כדרכה"] ∧
     (words.drop 10).take 3 = ["הבא", "על", "אחותו"]) ∧
    (a ≤ b → b < c → c ≤ d → apart a d = true) := by
  refine ⟨by decide, ?_⟩
  simp [apart] <;> omega

end Talmud.SeparateTimesForTheFine
