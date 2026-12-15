import VerifiedTalmud.Catalog
/-! 58a:4–5. Days are counted before the festival. Rabbi Yosei son of Rabbi Yehuda says adjacent is not less than fifteen days. Peras means half, half of the thirty days before Passover in which its laws are studied. Rabban Shimon ben Gamliel’s two weeks, fourteen days, is a different view; in this baraita on Passover study he is taken as the second Rabban Shimon ben Gamliel, father of Rabbi Yehuda HaNasi. -/
namespace Talmud.AdjacentMeansFifteenDays
open Catalog

def paragraph4 : List String := ["וכמה", "פרס", "פירש", "ר'", "יוסי", "בר'", "יהודה", "אין", "פרס", "פחות", "מט\"ו", "יום"]
def paragraph5 : List String := ["מאי", "משמע", "א\"ר", "אבהו", "פרוס", "פלגא", "פלגא", "דמאי", "פלגא", "דהלכות", "פסח", "כי", "הא", "דתניא", "שואלין", "ודורשין", "בהלכות", "פסח", "קודם", "לפסח", "ל'", "יום", "רשב\"ג", "אומר", "שתי", "שבתות:"]

def words : List String := paragraph4 ++ paragraph5
abbrev studyDays (rashbag : Bool) : Nat := if rashbag then 14 else 30
abbrev peras : Nat := studyDays false / 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 4).take 3 = ["יוסי", "בר'", "יהודה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 15).take 1 = ["אבהו"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 34).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 5 = ["אין", "פרס", "פחות", "מט\"ו", "יום"]) ∧
    (peras = 15) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 20).take 3 = ["פלגא", "דהלכות", "פסח"]) ∧
    (studyDays false = 30 ∧ studyDays true = 14 ∧ peras = studyDays false / 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdjacentMeansFifteenDays
