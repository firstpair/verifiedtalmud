import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6a:17–18. The first flag says the word is “the arm of His strength”, the second that it is “His right hand”. Rabbi Avin bar Rav Adda in the name of Rabbi Yitzḥak reads the right hand as the Torah, given “from His right hand” (Deuteronomy 33:2). The catalog entry ravin-b-rav-adda is taken to be this Rabbi Avin bar Rav Adda. The arm of strength is the tefillin, since “the Lord gives strength to His people” (Psalms 29:11). -/
namespace Talmud.RightHandAndArmOfStrength
open Catalog

def paragraph17 : List String := ["א\"ר", "אבין", "בר", "רב", "אדא", "א\"ר", "יצחק", "מנין", "שהקב\"ה", "מניח", "תפילין", "שנאמר", "(ישעיהו", "סב,", "ח)", "נשבע", "ה'", "בימינו", "ובזרוע", "עוזו"]
def paragraph18 : List String := ["בימינו", "זו", "תורה", "שנאמר", "(דברים", "לג,", "ב)", "מימינו", "אש", "דת", "למו", "ובזרוע", "עוזו", "אלו", "תפילין", "שנאמר", "(תהלים", "כט,", "יא)", "ה'", "עוז", "לעמו", "יתן"]

def words : List String := paragraph17 ++ paragraph18
abbrev isTorah (arm right : Bool) : Bool := right && !arm
abbrev isTefillin (arm right : Bool) : Bool := arm && !right

def inPassage (p : Person) : Bool :=
  if p = «ravin-b-rav-adda» then decide ((words.drop 1).take 4 = ["אבין", "בר", "רב", "אדא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 6).take 2 = ["יצחק", "מנין"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((paragraph17.drop 12).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (a : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 20).take 3 = ["בימינו", "זו", "תורה"]) ∧
    (isTorah a true = !a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 31).take 4 = ["ובזרוע", "עוזו", "אלו", "תפילין"]) ∧
    (isTefillin true r = !r)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RightHandAndArmOfStrength
