import VerifiedTalmud.Catalog
/-! 51a:15. For the objects considered, Rabbi Yose son of Rabbi Yehuda’s hand-held test and Rabbi Yehuda HaNasi’s additional material constraint separate exactly on nonmetal objects held in the hand. Both readings include the same object precisely when both the common and the added condition hold. -/
namespace Talmud.YoseAndTheMetalCriterion
open Catalog

def words : List String := ["דתניא", "(דברים", "טו,", "יז)", "מרצע", "אין", "לי", "אלא", "מרצע", "מנין", "לרבות", "הסול", "והסירא", "והמחט", "והמקדח", "והמכתב", "ת\"ל", "(דברים", "טו,", "יז)", "ולקחת", "לרבות", "כל", "דבר", "שנלקח", "ביד", "דברי", "רבי", "יוסי", "ברבי", "יהודה", "רבי", "אומר", "מרצע", "מה", "מרצע", "מיוחד", "של", "מתכת", "אף", "כל", "של", "מתכת"]

def included (hand metal strict : Bool) := hand && (!strict || metal)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 27).take 4 = ["רבי", "יוסי", "ברבי", "יהודה"]) else
  if p = «rabi» then decide ((words.drop 31).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (h m : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 21).take 5 = ["לרבות", "כל", "דבר", "שנלקח", "ביד"] ∧
     (words.drop 34).take 9 = ["מה", "מרצע", "מיוחד", "של", "מתכת", "אף", "כל", "של", "מתכת"]) ∧
    (included h m false ≠ included h m true ↔ h = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

theorem consequence (h m : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 31).take 12 = ["רבי", "אומר", "מרצע", "מה", "מרצע", "מיוחד", "של", "מתכת", "אף", "כל", "של", "מתכת"]) ∧
    ((included h m true && included h m false) = true ↔ h = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

end Talmud.YoseAndTheMetalCriterion
