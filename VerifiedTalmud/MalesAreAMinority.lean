import VerifiedTalmud.Catalog
/-! 20b:5–7. Births are taken as an even number 2k, half of them male, and m pregnancies end in miscarriage. Joined to the females, the miscarriages leave the males fewer than half. The first flag records that the animal gave milk, the second follows Rabbi Yehoshua as the baraita has it. -/
namespace Talmud.MalesAreAMinority
open Catalog

def paragraph5 : List String := ["ומי", "חייש", "ר'", "יהושע", "למיעוט", "והתנן", "היתה", "לה", "חמותה", "אינה", "חוששת", "יצאה", "מליאה", "חוששת", "ר'", "יהושע", "אומר", "אינה", "חוששת"]
def paragraph6 : List String := ["ואמרינן", "מאי", "טעמא", "דר'", "יהושע", "קסבר", "רוב", "מעוברות", "יולדות", "ומיעוט", "מפילות", "וכל", "היולדות", "מחצה", "זכרים", "ומחצה", "נקבות", "סמוך", "מיעוטא", "דמפילות", "למחצה", "דנקבות", "והוו", "להו", "זכרים", "מיעוטא", "ולמיעוטא", "לא", "חיישינן"]
def paragraph7 : List String := ["אלא", "איפוך", "והתניא", "חלב", "פוטר", "דברי", "ר'", "יהושע", "רבי", "עקיבא", "אומר", "חלב", "אינו", "פוטר"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev milkExempts (gaveMilk joshuaView : Bool) := gaveMilk && joshuaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 23).take 2 = ["יהושע", "קסבר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 56).take 3 = ["רבי", "עקיבא", "אומר"]) else
  false

theorem textualCase (k m : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 36).take 5 = ["סמוך", "מיעוטא", "דמפילות", "למחצה", "דנקבות"]) ∧
    (0 < m → 2 * k < k + (k + m)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 56).take 6 = ["רבי", "עקיבא", "אומר", "חלב", "אינו", "פוטר"]) ∧
    (milkExempts true true = true ∧ milkExempts true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MalesAreAMinority
