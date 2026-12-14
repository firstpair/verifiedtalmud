import VerifiedTalmud.Catalog
/-! 97b:19–20. View 0 is the first tanna; height is the scroll’s distance from the ground in handbreadths. Before it comes within ten handbreadths it may be rolled back; once it has, it is turned face down. View 1 is Rabbi Yehuda, view 2 Rabbi Shimon; a needle’s breadth is modeled as any positive height. Rabbi Yehuda permits rolling back while the scroll is off the ground at all, Rabbi Shimon even from the ground, since no rabbinic decree stands before sacred writings. In the mishna plain Rabbi Shimon is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.ScrollRolledFromTheRoof
open Catalog

def paragraph19 : List String := ["היה", "קורא", "בראש", "הגג", "ונתגלגל", "הספר", "מידו", "עד", "שלא", "הגיע", "לעשרה", "טפחים", "גוללו", "אצלו", "משהגיע", "לעשרה", "טפחים", "הופכו", "על", "הכתב"]
def paragraph20 : List String := ["רבי", "יהודה", "אומר", "אפילו", "אין", "מסולק", "מן", "הארץ", "אלא", "כמלא", "מחט", "גוללו", "אצלו", "ר'", "שמעון", "אומר", "אפילו", "בארץ", "עצמו", "גוללו", "אצלו", "שאין", "לך", "דבר", "משום", "שבות", "עומד", "בפני", "כתבי", "הקודש:"]

def words : List String := paragraph19 ++ paragraph20
abbrev mayRollBack (view height : Nat) : Bool := if view = 0 then 10 < height else if view = 1 then 0 < height else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 33).take 3 = ["ר'", "שמעון", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 7 = ["עד", "שלא", "הגיע", "לעשרה", "טפחים", "גוללו", "אצלו"]) ∧
    (mayRollBack 0 11 = true ∧ mayRollBack 0 10 = false ∧ mayRollBack 0 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 10 = ["אפילו", "אין", "מסולק", "מן", "הארץ", "אלא", "כמלא", "מחט", "גוללו", "אצלו"]) ∧
    (mayRollBack 1 1 = true ∧ mayRollBack 1 0 = false ∧ mayRollBack 2 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScrollRolledFromTheRoof
