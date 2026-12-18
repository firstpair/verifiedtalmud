import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 31a:12–13. The first paragraph contrasts four settings with parting over a halakhic teaching. Restrict the enumeration to those five alternatives. Both formulations identify the same topic. Mari adds the reason that the teaching gives the friends a way to remember one another. -/
namespace Talmud.MariOnPartingWithATeaching
open Catalog

def paragraph12 : List String := ["וכן", "לא", "יפטר", "אדם", "מחברו", "לא", "מתוך", "שיחה", "ולא", "מתוך", "שחוק", "ולא", "מתוך", "קלות", "ראש", "ולא", "מתוך", "דברים", "בטלים", "אלא", "מתוך", "דבר", "הלכה", "שכן", "מצינו", "בנביאים", "הראשונים", "שסיימו", "דבריהם", "בדברי", "שבח", "ותנחומים"]
def paragraph13 : List String := ["וכן", "תנא", "מרי", "בר", "בריה", "דרב", "הונא", "בריה", "דר'", "ירמיה", "בר", "אבא", "אל", "יפטר", "אדם", "מחבירו", "אלא", "מתוך", "דבר", "הלכה", "שמתוך", "כך", "זוכרהו"]

def words : List String := paragraph12 ++ paragraph13
inductive Topic1260 where
  | talk | laughter | frivolity | idle | halakha
  deriving DecidableEq
open Topic1260
abbrev excluded1260 := [talk,laughter,frivolity,idle]
abbrev parting1260 (t : Topic1260) := t = halakha

def inPassage (p : Person) : Bool :=
  if p = «mari-grandson-of-huna-berakhot» then decide ((words.drop 34).take 5 = ["מרי", "בר", "בריה", "דרב", "הונא"]) else
  false

theorem textualCase (t : Topic1260) :
    (inPassage «mari-grandson-of-huna-berakhot» = true ∧
     (words.drop 5).take 18 = ["לא", "מתוך", "שיחה", "ולא", "מתוך", "שחוק", "ולא", "מתוך", "קלות", "ראש", "ולא", "מתוך", "דברים", "בטלים", "אלא", "מתוך", "דבר", "הלכה"]) ∧
    (t ∉ excluded1260 ↔ parting1260 t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «mari-grandson-of-huna-berakhot» = true ∧
     (words.drop 32).take 7 = ["וכן", "תנא", "מרי", "בר", "בריה", "דרב", "הונא"] ∧
     (words.drop 44).take 11 = ["אל", "יפטר", "אדם", "מחבירו", "אלא", "מתוך", "דבר", "הלכה", "שמתוך", "כך", "זוכרהו"]) ∧
    (parting1260 halakha ∧ (∀ t, parting1260 t → t ∉ excluded1260)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨rfl, ?_⟩
  intro t
  cases t <;> decide

end Talmud.MariOnPartingWithATeaching
