import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 49b:7–8. The flags mark words of Torah and the comparison to a thigh. The school of Rav Anan: as the thigh is covered, so Torah is studied in private. The flags mark deeds done in public, such as funerals and weddings, and deeds done in private. Rabbi Elazar reasons a fortiori: if even public deeds call for modesty, private ones all the more. He is taken as Rabbi Elazar ben Pedat, the Amora. -/
namespace Talmud.ThighHiddenAndWalkingHumbly
open Catalog

def paragraph7 : List String := ["תנא", "דבי", "רב", "ענן", "מאי", "דכתיב", "(שיר", "השירים", "ז,", "ב)", "חמוקי", "ירכיך", "למה", "נמשלו", "דברי", "תורה", "כירך", "לומר", "לך", "מה", "ירך", "בסתר", "אף", "דברי", "תורה", "בסתר"]
def paragraph8 : List String := ["והיינו", "דא\"ר", "אלעזר", "מאי", "דכתיב", "(מיכה", "ו,", "ח)", "הגיד", "לך", "אדם", "מה", "טוב", "ומה", "ה'", "דורש", "ממך", "כי", "אם", "עשות", "משפט", "ואהבת", "חסד", "והצנע", "לכת", "עם", "אלהיך", "עשות", "משפט", "זה", "הדין", "ואהבת", "חסד", "זו", "גמילות", "חסדים", "והצנע", "לכת", "עם", "אלהיך", "זו", "הוצאת", "המת", "והכנסת", "כלה", "לחופה", "והלא", "דברים", "ק\"ו", "ומה", "דברים", "שדרכן", "לעשותן", "בפרהסיא", "אמרה", "תורה", "הצנע", "לכת", "דברים", "שדרכן", "לעשותן", "בצנעא", "על", "אחת", "כמה", "וכמה"]

def words : List String := paragraph7 ++ paragraph8
abbrev inPrivate (torahWords likeThigh : Bool) := torahWords && likeThigh
abbrev modest (publicByNature privateByNature : Bool) := publicByNature || privateByNature

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 1).take 3 = ["דבי", "רב", "ענן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 28).take 2 = ["אלעזר", "מאי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «micah» then decide ((paragraph8.drop 5).take 3 = ["(מיכה", "ו,", "ח)"]) else
  false

theorem textualCase (t : Bool) :
    (participant «micah» = true) ∧
    ((inPassage «rav-anan» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 19).take 7 = ["מה", "ירך", "בסתר", "אף", "דברי", "תורה", "בסתר"]) ∧
    (inPrivate true true = true ∧ inPrivate t false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p f : Bool) :
    (participant «micah» = true) ∧
    ((inPassage «rav-anan» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 49).take 4 = ["והצנע", "לכת", "עם", "אלהיך"]) ∧
    (modest true p = true ∧ modest f true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

end Talmud.ThighHiddenAndWalkingHumbly
