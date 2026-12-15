import VerifiedTalmud.Catalog
/-! 34a:8. Read our teacher as Rav with the aligned edition. The first report puts the view outside his rule. Compare the repeated predicate with the negative particle in the corrected transmission. -/
namespace Talmud.CorrectingTheDispatchAboutOurTeacher
open Catalog

def words : List String := ["והא", "שלחו", "מתם", "לדברי", "ר'", "יוסי", "בר", "חנינא", "מוצא", "מכלל", "רבינו", "אין", "מוצא", "איתמר"]

abbrev first := (words.drop 8).take 3
abbrev correction := words.drop 11

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 4).take 4 = ["ר'", "יוסי", "בר", "חנינא"]) else
  if p = «rav» then decide ((words.drop 10).take 1 = ["רבינו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 8 = ["לדברי", "ר'", "יוסי", "בר", "חנינא", "מוצא", "מכלל", "רבינו"]) ∧
    (first = ["מוצא","מכלל","רבינו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 3 = ["אין", "מוצא", "איתמר"]) ∧
    (correction.take 1 = ["אין"] ∧ correction[1]? = first[0]? ∧ correction[2]? = some "איתמר") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CorrectingTheDispatchAboutOurTeacher
