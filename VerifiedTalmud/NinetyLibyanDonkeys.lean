import VerifiedTalmud.Catalog
/-! 5b:3–4. Each person had ninety. Reading 1 takes it as the place’s name. Reading 2 takes it as slackening from words of Torah. The Rabbi Ḥanina and Rabbi Eliezer of the preceding question are not modeled. -/
namespace Talmud.NinetyLibyanDonkeys
open Catalog

def paragraph3 : List String := ["אמר", "ר'", "חנינא", "שאלתי", "את", "ר'", "אליעזר", "בבית", "מותבא", "רבא", "מה", "נשתנו", "פטרי", "חמורים", "מפטרי", "סוסים", "וגמלים", "א\"ל", "גזירת", "הכתוב", "היא", "ועוד", "שסייעו", "ישראל", "בשעת", "יציאתם", "ממצרים", "שאין", "לך", "כל", "אחד", "ואחד", "מישראל", "שלא", "היו", "עמו", "תשעים", "חמורים", "לובים", "טעונים", "מכספה", "וזהבה", "של", "מצרים"]
def paragraph4 : List String := ["ועוד", "שאלתיו", "מאי", "לשון", "רפידים", "ואמר", "לי", "רפידים", "שמה", "כתנאי", "ר'", "אליעזר", "אומר", "רפידים", "שמה", "ר'", "יהושע", "אומר", "שריפו", "עצמן", "מדברי", "תורה", "וכן", "הוא", "אומר", "(ירמיהו", "מז,", "ג)", "לא", "הפנו", "אבות", "אל", "בנים", "מרפיון", "ידים"]

def words : List String := paragraph3 ++ paragraph4
abbrev reading (p : Person) : Option Nat := if p = «rabbi-eliezer-b-hyrcanus» then some 1 else if p = «rabbi-yehoshua-b-hananyah» then some 2 else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 55).take 2 = ["אליעזר", "אומר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 60).take 1 = ["יהושע"]) else
  false

theorem textualCase (each total : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 36).take 3 = ["תשעים", "חמורים", "לובים"]) ∧
    (each = 90 → total = each + each → total = 180) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 62).take 4 = ["שריפו", "עצמן", "מדברי", "תורה"]) ∧
    (reading «rabbi-eliezer-b-hyrcanus» = some 1 ∧ reading «rabbi-yehoshua-b-hananyah» = some 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NinetyLibyanDonkeys
