import VerifiedTalmud.Catalog
/-! 2a:7. The inference would extend exemption for a completed act to a thwarted attempt. Apply it also to the stoning case with the completed outcome exempt. It precludes every case of imposing the ordinary corresponding penalty under that premise. Rabbi Yehoshua ben Levi’s report includes a parenthetical attribution to Rabbi Shimon ben Lakish. A sanction must match what was planned yet leave descendants untouched. The conflict arises exactly for an intended hereditary disability. -/
namespace Talmud.APunishmentConfinedToTheWitness
open Catalog

def words : List String := ["בר", "פדא", "אומר", "ק\"ו", "ומה", "המחלל", "אינו", "מתחלל", "הבא", "לחלל", "ולא", "חילל", "אינו", "דין", "שלא", "יתחלל", "מתקיף", "לה", "רבינא", "אם", "כן", "בטלת", "תורת", "עדים", "זוממין"]
def context2ap6 : List String := ["מנהני", "מילי", "א\"ר", "יהושע", "בן", "לוי", "(אמר", "ר\"ש", "בן", "לקיש)", "דאמר", "קרא", "(דברים", "יט,", "יט)", "ועשיתם", "לו", "כאשר", "זמם", "לו", "ולא", "לזרעו", "וליפסלוהו", "לדידיה", "ולא", "ליפסלו", "לזרעיה", "בעינן", "כאשר", "זמם", "לעשות", "וליכא"]
def context2bp1 : List String := ["ומה", "הסוקל", "אינו", "נסקל", "הבא", "לסקול", "ולא", "סקל", "אינו", "דין", "שלא", "יסקל", "אלא", "מחוורתא", "כדשנינן", "מעיקרא:"]


def attemptExempt (actualExempt : Bool) := actualExempt
def possible (intendedDescendants penalizeDescendants : Bool) :=
  !penalizeDescendants && (penalizeDescendants == intendedDescendants)

def inPassage (p : Person) : Bool :=
  if p = «bar-padda» then decide ((words.drop 0).take 2 = ["בר", "פדא"]) else
  if p = «ravina-(i)» then decide ((words.drop 16).take 3 = ["מתקיף", "לה", "רבינא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((context2ap6.drop 3).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context2ap6.drop 7).take 3 = ["ר\"ש", "בן", "לקיש)"]) else
  false

theorem overreach (disqualifierExempt : Bool) :
    (inPassage «bar-padda» = true ∧
     inPassage «ravina-(i)» = true ∧
     (context2bp1.drop 0).take 4 = ["ומה", "הסוקל", "אינו", "נסקל"] ∧
     (words.drop 4).take 8 = ["ומה", "המחלל", "אינו", "מתחלל", "הבא", "לחלל", "ולא", "חילל"] ∧
     (words.drop 19).take 6 = ["אם", "כן", "בטלת", "תורת", "עדים", "זוממין"]) ∧
    ((attemptExempt disqualifierExempt = true ∧ attemptExempt true = false) ↔ False) := by
  refine ⟨by decide, ?_⟩
  cases disqualifierExempt <;> decide

theorem earlierReading (d : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «ravina-(i)» = true ∧
     (context2ap6.drop 19).take 3 = ["לו", "ולא", "לזרעו"] ∧
     (context2ap6.drop 27).take 5 = ["בעינן", "כאשר", "זמם", "לעשות", "וליכא"] ∧
     (context2bp1.drop 12).take 4 = ["אלא", "מחוורתא", "כדשנינן", "מעיקרא:"] ∧
     (words.drop 16).take 9 = ["מתקיף", "לה", "רבינא", "אם", "כן", "בטלת", "תורת", "עדים", "זוממין"]) ∧
    ((possible d true = true ∨ possible d false = true) ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.APunishmentConfinedToTheWitness
