import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 81b:1. Accept Rabbi Yosei’s classification outside personal affliction. The remaining question for Rav Adda bar Ahava and Rav Huna is whether a matter between spouses still supplies grounds for annulment. Under Rav Huna’s explanation, familiarity defeats the proposed disruption as an independent ground in this example. The next teaching supports Rav Adda instead. This test models the analogy only. -/
namespace Talmud.FoxAndItsDen
open Catalog

def words : List String := ["שלא", "מצינו", "שועל", "שמת", "בעפר", "פיר"]

def context81ap10 : List String := ["מאי", "רב", "אדא", "בר", "אהבה", "אומר", "מפר", "רב", "הונא", "אומר", "אין", "מפר"]
def context81ap8 : List String := ["א\"ר", "יוסי", "אין", "אלו", "נדרי", "עינוי", "נפש", "איבעיא", "להו", "לר'", "יוסי", "מהו", "שיפר", "משום", "דברים", "שבינו", "לבינה", "ת\"ש", "א\"ר", "יוסי", "אין", "אלו", "נדרי", "עינוי", "נפש", "אבל", "דברים", "שבינו", "לבינה", "הויין"]
def context81bp2 : List String := ["תניא", "כוותיה", "דרב", "אדא", "בר", "אהבה", "דברים", "שיש", "בהן", "עינוי", "נפש", "מפר", "בין", "בינו", "לבינה", "בין", "בינה", "לבין", "אחרים", "שאין", "בהן", "עינוי", "נפש", "בינו", "לבינה", "מפר", "בינה", "לבין", "אחרים", "אינו", "מפר", "כיצד", "אמרה", "קונם", "פירות", "עלי", "ה\"ז", "יפר", "קונם", "שאיני", "עושה", "לפי", "אבא", "לפי", "אחיך", "לפי", "אביך", "לפי", "אחי", "ושלא", "אתן", "תבן", "לפני", "בהמתך", "ומים", "לפני", "בקרך", "אין", "יכול", "להפר"]
def mayAnnul (suffering between : Bool) := suffering || between
def familiar (accustomed disruption : Bool) := disruption && !accustomed
def inPassage (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((context81ap10.drop 1).take 6 = ["רב", "אדא", "בר", "אהבה", "אומר", "מפר"]) else
  if p = «rav-huna» then decide ((context81ap10.drop 7).take 5 = ["רב", "הונא", "אומר", "אין", "מפר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context81ap8.drop 0).take 7 = ["א\"ר", "יוסי", "אין", "אלו", "נדרי", "עינוי", "נפש"]) else
  false

theorem textualCase (between : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 6 = ["שלא", "מצינו", "שועל", "שמת", "בעפר", "פיר"]) ∧
    (mayAnnul false between = between ∧ mayAnnul true between = true) := by
  refine ⟨by decide, ?_⟩
  cases between <;> decide

theorem consequence (disrupted : Bool) :
    (inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 2).take 4 = ["שועל", "שמת", "בעפר", "פיר"]) ∧
    (((context81bp2.drop 0).take 6 = ["תניא", "כוותיה", "דרב", "אדא", "בר", "אהבה"]) ∧ (familiar true disrupted = false ∧ familiar false disrupted = disrupted)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases disrupted <;> decide

end Talmud.FoxAndItsDen
