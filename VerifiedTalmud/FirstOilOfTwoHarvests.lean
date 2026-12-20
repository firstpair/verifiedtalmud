import VerifiedTalmud.Catalog
/-! 86a:11, 86a:14–15. Use the specified destinations. Rabbi Yehuda varies placement at the basket. The classification concerns stages of extraction and does not forbid using finer oil for a meal offering. Reset the extraction stages when starting a new harvest, including the alternative of stones in the second stage. The third extraction does not reset the sequence. -/
namespace Talmud.FirstOilOfTwoHarvests
open Catalog

def paragraph11 : List String := ["הראשון", "למנורה", "והשאר", "למנחות"]
def paragraph14 : List String := ["חזר", "וטחן", "וטען", "זה", "שלישי"]
def paragraph15 : List String := ["הראשון", "למנורה", "והשאר", "למנחות"]
def context86ap8 : List String := ["הזית", "הראשון", "מגרגרו", "בראש", "הזית", "וכותש", "ונותן", "לתוך", "הסל", "ר'", "יהודה", "אומר", "סביבות", "הסל", "זה", "ראשון"]
def context86ap12 : List String := ["השני", "מגרגרו", "בראש", "הגג", "וכותש", "ונותן", "לתוך", "הסל", "רבי", "יהודה", "אומר", "סביבות", "הסל", "זה", "ראשון"]
def context86ap13 : List String := ["טוען", "בקורה", "ורבי", "יהודה", "אומר", "באבנים", "זה", "שני"]
def words : List String := paragraph11 ++ paragraph14 ++ paragraph15

inductive Press where
  | crushed | pressed | reground
  deriving DecidableEq
def lamp (p : Press) := decide (p = .crushed)
def reservedForMeals (p : Press) := decide (p = .pressed ∨ p = .reground)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context86ap8.drop 9).take 5 = ["ר'", "יהודה", "אומר", "סביבות", "הסל"]) else
  false

theorem firstHarvest (p : Press) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["הראשון", "למנורה", "והשאר", "למנחות"]) ∧
    (reservedForMeals p = !lamp p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem secondHarvest :
    ((context86ap12.drop 0).take 4 = ["השני", "מגרגרו", "בראש", "הגג"] ∧
     (context86ap13.drop 2).take 4 = ["ורבי", "יהודה", "אומר", "באבנים"] ∧
     (words.drop 4).take 5 = ["חזר", "וטחן", "וטען", "זה", "שלישי"] ∧
     (words.drop 9).take 4 = ["הראשון", "למנורה", "והשאר", "למנחות"]) ∧
    (lamp .reground = false ∧ reservedForMeals .reground = true ∧ lamp .crushed = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstOilOfTwoHarvests
