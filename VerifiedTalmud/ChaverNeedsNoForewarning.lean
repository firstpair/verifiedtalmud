import VerifiedTalmud.Catalog
/-! 9b:8–9. The first flag marks an unwitting killing, the second that he meant to kill something else, such as an animal. One who had such intent is not exiled. The flag marks a ḥaver who knows the law. The mishna follows Rabbi Yosei son of Rabbi Yehuda: forewarning only separates the unwitting from the deliberate, so a ḥaver needs none. -/
namespace Talmud.ChaverNeedsNoForewarning
open Catalog

def paragraph8 : List String := ["ורבי", "יהודה", "בבלי", "דעת", "פרט", "למתכוין", "הוא", "דאתא:"]
def paragraph9 : List String := ["ר'", "יוסי", "אומר", "השונא", "נהרג", "כו':", "והא", "לא", "אתרו", "ביה", "מתניתין", "רבי", "יוסי", "בר", "יהודה", "היא", "דתניא", "רבי", "יוסי", "בר", "יהודה", "אומר", "חבר", "אינו", "צריך", "התראה", "לפי", "שלא", "ניתנה", "התראה", "אלא", "להבחין", "בין", "שוגג", "למזיד:"]

def words : List String := paragraph8 ++ paragraph9
abbrev exiled (unwitting intendedOther : Bool) : Bool := unwitting && !intendedOther
abbrev needsWarning (p : Person) (chaver : Bool) : Bool := !(chaver && decide (p = «rabbi-yose-b-yehudah»))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ורבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 8).take 3 = ["ר'", "יוסי", "אומר"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 19).take 4 = ["רבי", "יוסי", "בר", "יהודה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 2).take 4 = ["בבלי", "דעת", "פרט", "למתכוין"]) ∧
    (exiled u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 30).take 4 = ["חבר", "אינו", "צריך", "התראה"]) ∧
    (needsWarning «rabbi-yose-b-yehudah» c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ChaverNeedsNoForewarning
