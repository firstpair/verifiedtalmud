import VerifiedTalmud.Catalog
/-! 89b:11–12. The day counts from the proclamation in Ezra 10:8. Whoever did not come within three days had all his property forfeited by the decision of the princes and elders. The flags mark a father and a head of the people. Joshua 19:51 pairs the heads with the fathers: as fathers bequeath to their sons as they wish, so the heads allot to the people as they wish. Rabbi Elazar here is the Amora Rabbi Elazar ben Pedat; Elazar the priest and Joshua son of Nun are named in the verse. -/
namespace Talmud.CourtMayDeclareOwnerless
open Catalog

def paragraph11 : List String := ["דאמר", "ר'", "יצחק", "מנין", "שהפקר", "ב\"ד", "היה", "הפקר", "שנא'", "(עזרא", "י,", "ח)", "כל", "אשר", "לא", "יבא", "לשלשת", "הימים", "בעצת", "השרים", "והזקנים", "יחרם", "כל", "רכושו", "והוא", "יבדל", "מקהל", "הגולה"]
def paragraph12 : List String := ["ר'", "אלעזר", "אמר", "מהכא", "(יהושע", "יט,", "נא)", "אלה", "הנחלות", "אשר", "נחלו", "אלעזר", "הכהן", "ויהושע", "בן", "נון", "וראשי", "האבות", "למטות", "בני", "ישראל", "וכי", "מה", "ענין", "ראשים", "אצל", "אבות", "אלא", "לומר", "לך", "מה", "אבות", "מנחילין", "בניהם", "כל", "מה", "שירצו", "אף", "ראשים", "מנחילין", "את", "העם", "כל", "מה", "שירצו"]

def words : List String := paragraph11 ++ paragraph12
abbrev forfeits (arrivalDay : Nat) : Bool := 3 < arrivalDay
abbrev mayAllot (isFather isHead : Bool) : Bool := isFather || isHead

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 2).take 1 = ["יצחק"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 29).take 2 = ["אלעזר", "אמר"]) else
  if p = «elazar» then decide ((words.drop 39).take 2 = ["אלעזר", "הכהן"]) else
  if p = «joshua» then decide ((words.drop 41).take 3 = ["ויהושע", "בן", "נון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «elazar» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 21).take 3 = ["יחרם", "כל", "רכושו"]) ∧
    (forfeits 4 = true ∧ forfeits 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «elazar» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 65).take 8 = ["אף", "ראשים", "מנחילין", "את", "העם", "כל", "מה", "שירצו"]) ∧
    (mayAllot false true = true ∧ mayAllot true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.CourtMayDeclareOwnerless
