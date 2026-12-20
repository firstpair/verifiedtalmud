import VerifiedTalmud.Catalog
import VerifiedTalmud.PaschalDates
/-! 7b:3, 7b:4, 7b:5, 7b:6–7, 7b:8. Read the first clause with the eventual reconstruction. Even before telling the two burnt-offerings apart, the model bars tithe funds for either and allows ordinary funds on these days. Group the generally permitted meats, the extra priestly portions, and the excluded birds and meal offerings separately. Exclusion takes priority and the priestly distinction matters only for a qualifying extra portion. Hold the obligatory offering fixed. The objection rules out the proposed inference. Its funding test is invariant when the day changes. Compare the proposed time restriction with the reconstructed one, using ordinary funds. Their precise difference is a Festival-day offering of appearance. The separate issue of laying hands is held aside. Apply Rav Ashi’s distinction between the fourteenth and fifteenth to the Festival peace-offering. Treat recourse to tithe as supplementation, leaving its mechanics open. The comparison is limited to the clause he identifies. -/
namespace Talmud.TwoKindsOfFestivalBurntOffering
open Catalog

def paragraph3 : List String := ["מתני׳", "עולות", "במועד", "באות", "מן", "החולין", "והשלמים", "מן", "המעשר", "יום", "טוב", "הראשון", "של", "פסח", "ב\"ש", "אומרים", "מן", "החולין", "ובית", "הלל", "אומרים", "מן", "המעשר"]
def paragraph4 : List String := ["ישראל", "יוצאין", "ידי", "חובתן", "בנדרים", "ונדבות", "ובמעשר", "בהמה", "והכהנים", "בחטאות", "ואשמות", "ובבכור", "ובחזה", "ושוק", "אבל", "לא", "בעופות", "ולא", "במנחות:"]
def paragraph5 : List String := ["גמ׳", "אלא", "עולות", "במועד", "הוא", "דבאות", "מן", "החולין", "הא", "ביום", "טוב", "מן", "המעשר", "אמאי", "דבר", "שבחובה", "היא", "וכל", "דבר", "שבחובה", "אינו", "בא", "אלא", "מן", "החולין"]
def paragraph6 : List String := ["וכי", "תימא", "הא", "קא", "משמע", "לן", "דעולות", "במועד", "באות", "ביום", "טוב", "אינן", "באות", "כמאן", "כבית", "שמאי"]
def paragraph7 : List String := ["דתנן", "בית", "שמאי", "אומרים", "מביאין", "שלמים", "ואין", "סומכין", "עליהן", "אבל", "לא", "עולות", "ובית", "הלל", "אומרים", "מביאין", "שלמים", "ועולות", "וסומכין", "עליהן"]
def paragraph8 : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "עולות", "נדרים", "ונדבות", "במועד", "באות", "ביום", "טוב", "אינן", "באות", "ועולת", "ראייה", "באה", "אפילו", "ביו\"ט", "וכשהיא", "באה", "אינה", "באה", "אלא", "מן", "החולין", "ושלמי", "שמחה", "באין", "אף", "מן", "המעשר", "וחגיגת", "יום", "טוב", "הראשון", "של", "פסח", "בית", "שמאי", "אומרים", "מן", "החולין", "ובית", "הלל", "אומרים", "מן", "המעשר"]
def context7bp10 : List String := ["מאי", "שנא", "חגיגת", "יום", "טוב", "הראשון", "של", "פסח", "אמר", "רב", "אשי", "הא", "קא", "משמע", "לן", "חגיגת", "חמשה", "עשר", "אין", "חגיגת", "ארבעה", "עשר", "לא"]
def context7bp9 : List String := ["תניא", "נמי", "הכי", "עולות", "נדרים", "ונדבות", "במועד", "באות", "ביום", "טוב", "אינן", "באות", "ועולת", "ראייה", "באה", "אפי'", "ביום", "טוב", "וכשהיא", "באה", "אינה", "באה", "אלא", "מן", "החולין", "ושלמי", "שמחה", "באין", "אף", "מן", "המעשר", "וחגיגת", "יום", "טוב", "הראשון", "של", "פסח", "בית", "שמאי", "אומרים", "מן", "החולין", "ובית", "הלל", "אומרים", "מן", "המעשר"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8

def burnt (appearance holiday tithe : Bool) := (appearance || !holiday) && !tithe
def joy (priest common priestPart excluded : Bool) := !excluded && (common || (priest && priestPart))
def hagiga (d : Nat) (hillel supplement : Bool) :=
  PaschalDates.restriction «rav-ashi» d ∧ (supplement = true → hillel = true)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context7bp10.drop 9).take 2 = ["רב", "אשי"]) else
  false

theorem funds (kind tithe : Bool) :
    ((words.drop 1).take 5 = ["עולות", "במועד", "באות", "מן", "החולין"]) ∧
    (burnt kind false tithe = !tithe) := by
  refine ⟨by decide, ?_⟩
  cases kind <;> cases tithe <;> decide

theorem portions (general extra excluded : Bool) :
    ((words.drop 31).take 11 = ["והכהנים", "בחטאות", "ואשמות", "ובבכור", "ובחזה", "ושוק", "אבל", "לא", "בעופות", "ולא", "במנחות:"]) ∧
    (joy true general extra excluded ≠ joy false general extra excluded ↔ general = false ∧ extra = true ∧ excluded = false) := by
  refine ⟨by decide, ?_⟩
  cases general <;> cases extra <;> cases excluded <;> decide

theorem obligation (holiday tithe : Bool) :
    ((words.drop 56).take 11 = ["דבר", "שבחובה", "היא", "וכל", "דבר", "שבחובה", "אינו", "בא", "אלא", "מן", "החולין"]) ∧
    (burnt true holiday tithe = burnt true false tithe ∧ burnt true holiday true = false) := by
  refine ⟨by decide, ?_⟩
  cases holiday <;> cases tithe <;> decide

theorem twoReadings (kind holiday : Bool) :
    ((context7bp9.drop 12).take 6 = ["ועולת", "ראייה", "באה", "אפי'", "ביום", "טוב"] ∧
     (words.drop 76).take 7 = ["ביום", "טוב", "אינן", "באות", "כמאן", "כבית", "שמאי"] ∧
     (words.drop 95).take 8 = ["ובית", "הלל", "אומרים", "מביאין", "שלמים", "ועולות", "וסומכין", "עליהן"]) ∧
    (burnt kind holiday false ≠ (!holiday) ↔ kind = true ∧ holiday = true) := by
  refine ⟨by decide, ?_⟩
  cases kind <;> cases holiday <;> decide

theorem supplement (d : Nat) (mix : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 103).take 4 = ["חסורי", "מיחסרא", "והכי", "קתני"] ∧
     (words.drop 134).take 6 = ["וחגיגת", "יום", "טוב", "הראשון", "של", "פסח"]) ∧
    ((hagiga d true mix ∧ ¬hagiga d false mix) ↔ d = 15 ∧ mix = true) := by
  refine ⟨by decide, ?_⟩
  cases mix <;> simp [hagiga, PaschalDates.restriction]

end Talmud.TwoKindsOfFestivalBurntOffering
