import VerifiedTalmud.Catalog
/-! 72a:1. The reply qualifies Dimi’s report at Menachot 71b:11. Each flag records whether Meir agrees with Akiva on fodder at that stage. Interchanging the stages preserves the one-agreement condition. Take the aligned explanation that the two agree before one third of growth. The bare wording at 72a:1 leaves the stage implicit. -/
namespace Talmud.PartialAgreementAboutFodder
open Catalog

def words : List String := ["סבר", "לה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא:"]

def context71bp11 : List String := ["אלא", "כי", "אתא", "רב", "דימי", "אמר", "רבי", "מאיר", "בשיטת", "רבי", "עקיבא", "רבו", "אמר", "אף", "לאדם", "נמי", "לא", "הויא", "קצירה", "דתנן", "המנמר", "שדה", "ושייר", "בו", "קלחים", "לחים", "רבי", "עקיבא", "אומר", "פאה", "לכל", "אחד", "ואחד"]
abbrev agreement1891 (early late : Bool) := early != late
def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((context71bp11.drop 3).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-meir» then decide ((context71bp11.drop 6).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-akiva» then decide ((context71bp11.drop 9).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["סבר", "לה", "כוותיה", "בחדא"] ∧
     (words.drop 4).take 3 = ["ופליג", "עליה", "בחדא:"]) ∧
    ((agreement1891 a b = agreement1891 b a ∧ (a,b) ≠ (b,a)) ↔ agreement1891 a b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 7 = ["סבר", "לה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא:"]) ∧
    ((agreement1891 a b = true ∧ a = true) ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PartialAgreementAboutFodder
