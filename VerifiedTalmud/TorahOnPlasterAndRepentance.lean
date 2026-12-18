import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 35b:10–12. The first flag marks Rabbi Shimon’s view, which reads the verse written below the Torah as leaving room for repentance. Rabbi Yehuda reads the verse as leaving no remedy. Rava bar Sheila, who gives Rabbi Shimon’s source, is not linked. -/
namespace Talmud.TorahOnPlasterAndRepentance
open Catalog

def paragraph10 : List String := ["ר'", "שמעון", "אומר", "על", "גבי", "סיד", "כתבוה", "וכתבו", "להן", "למטה", "(דברים", "כ,", "יח)", "למען", "אשר", "לא", "ילמדו", "אתכם", "לעשות", "ככל", "וגו'", "הא", "למדת", "שאם", "היו", "חוזרין", "בתשובה", "היו", "מקבלין", "אותן"]
def paragraph11 : List String := ["אמר", "רבא", "בר", "שילא", "מ\"ט", "דרבי", "שמעון", "דכתיב", "(ישעיהו", "לג,", "יב)", "והיו", "עמים", "משרפות", "סיד", "על", "עסקי", "סיד"]
def paragraph12 : List String := ["ור'", "יהודה", "כי", "סיד", "מה", "סיד", "אין", "לו", "תקנה", "אלא", "שריפה", "אף", "אותם", "הכותים", "אין", "להם", "תקנה", "אלא", "שריפה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev received (shimonView repent : Bool) := shimonView && repent

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["שמעון", "אומר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 49).take 3 = ["יהודה", "כי", "סיד"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rava-b-sheila» then decide ((paragraph11.drop 0).take 4 = ["אמר", "רבא", "בר", "שילא"]) else
  false

theorem textualCase (r : Bool) :
    (participant «rava-b-sheila» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 7 = ["שאם", "היו", "חוזרין", "בתשובה", "היו", "מקבלין", "אותן"]) ∧
    (received true r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (participant «rava-b-sheila» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 62).take 5 = ["אין", "להם", "תקנה", "אלא", "שריפה"]) ∧
    (received false r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TorahOnPlasterAndRepentance
