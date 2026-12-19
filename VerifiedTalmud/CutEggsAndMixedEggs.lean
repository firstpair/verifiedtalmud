import VerifiedTalmud.Catalog
/-! 64a:3–4. Model the availability of the two signs, before considering their legal weight. Cutting can remove the evidence of the ends without destroying the arrangement of white and yolk. In this exchange the form in which a disqualified egg may be sold may not be bought back. Thus losing both tests cannot explain a permitted purchase. Rabbi Zeira questions the authority of the signs themselves. -/
namespace Talmud.CutEggsAndMixedEggs
open Catalog

def paragraph3 : List String := ["לא", "צריכא", "דחתוכות", "וליבדוק", "בחלמון", "וחלבון", "בטרופות", "בקערה"]
def paragraph4 : List String := ["וכה\"ג", "מי", "זבנינן", "מינייהו", "והא", "תניא", "אין", "מוכרין", "ביצת", "טרפה", "לעובד", "כוכבים", "אלא", "א\"כ", "טרופה", "בקערה", "לפיכך", "אין", "לוקחין", "מהם", "ביצים", "טרופות", "בקערה"]

def words : List String := paragraph3 ++ paragraph4
def context64ap5 : List String := ["אלא", "אמר", "ר'", "זירא", "סימנין", "לאו", "דאורייתא", "דאי", "לא", "תימא", "הכי", "הא", "דאמר", "רב", "אסי", "שמנה", "ספיקות", "הן", "ליבדוק", "בביצים", "דידהו", "אלא", "ש\"מ", "סימנין", "לאו", "דאורייתא"]
def context64ap2 : List String := ["ותניא", "גבי", "ביצים", "אלו", "הן", "סימני", "ביצים", "כל", "שכודרת", "ועגולגולת", "ראשה", "אחד", "כד", "וראשה", "אחד", "חד", "טהורה", "ב'", "ראשיה", "כדין", "או", "ב'", "ראשיה", "חדין", "טמאין", "חלבון", "מבחוץ", "וחלמון", "מבפנים", "טהורה", "חלמון", "מבחוץ", "וחלבון", "מבפנים", "טמאה", "חלמון", "וחלבון", "מעורבין", "זה", "בזה", "בידוע", "שהיא", "ביצת", "השרץ"]
inductive State where
  | whole | cut | mixed
  deriving DecidableEq
def shape (s : State) := s == .whole
def layers (s : State) := s != .mixed
def eligiblePurchase (s : State) := s != .mixed
def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context64ap5.drop 2).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase (s : State) :
    ((words.drop 2).take 6 = ["דחתוכות", "וליבדוק", "בחלמון", "וחלבון", "בטרופות", "בקערה"]) ∧
    (((context64ap2.drop 10).take 7 = ["ראשה", "אחד", "כד", "וראשה", "אחד", "חד", "טהורה"] ∧ (context64ap2.drop 25).take 5 = ["חלבון", "מבחוץ", "וחלמון", "מבפנים", "טהורה"]) ∧ ((shape s = false ∧ layers s = true) ↔ s = .cut)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : State) :
    (inPassage «rav-zera» = true ∧
     (words.drop 14).take 10 = ["אין", "מוכרין", "ביצת", "טרפה", "לעובד", "כוכבים", "אלא", "א\"כ", "טרופה", "בקערה"] ∧
     (words.drop 24).take 7 = ["לפיכך", "אין", "לוקחין", "מהם", "ביצים", "טרופות", "בקערה"]) ∧
    (((context64ap5.drop 4).take 3 = ["סימנין", "לאו", "דאורייתא"]) ∧ (eligiblePurchase s = true → shape s = true ∨ layers s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CutEggsAndMixedEggs
