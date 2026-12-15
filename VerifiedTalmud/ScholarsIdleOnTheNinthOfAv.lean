import VerifiedTalmud.Catalog
/-! 54b:4. The first flag marks a place whose custom is to work on the Ninth of Av, the second a Torah scholar. One follows the local custom, but scholars are idle everywhere. The first flag marks the view of Rabban Shimon ben Gamliel, the second a recognized scholar. He says that one may always make himself a Torah scholar, so anyone may refrain; the first tanna allows it only to scholars. Rabban Shimon ben Gamliel of the Mishnah is taken to be Rabban Shimon ben Gamliel II. -/
namespace Talmud.ScholarsIdleOnTheNinthOfAv
open Catalog

def words : List String := ["מתני׳", "מקום", "שנהגו", "לעשות", "מלאכה", "בתשעה", "באב", "עושין", "מקום", "שנהגו", "שלא", "לעשות", "מלאכה", "אין", "עושין", "ובכל", "מקום", "תלמידי", "חכמים", "בטלים", "רשב\"ג", "אומר", "לעולם", "יעשה", "אדם", "עצמו", "תלמיד", "חכם:"]

abbrev works (customWork scholar : Bool) : Bool := customWork && !scholar
abbrev mayRefrain (rsbg scholar : Bool) : Bool := scholar || rsbg

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 20).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem textualCase (c s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 15).take 5 = ["ובכל", "מקום", "תלמידי", "חכמים", "בטלים"]) ∧
    (works true false = true ∧ works false s = false ∧ works c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 22).take 6 = ["לעולם", "יעשה", "אדם", "עצמו", "תלמיד", "חכם:"]) ∧
    (mayRefrain true s = true ∧ mayRefrain false false = false ∧ mayRefrain r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.ScholarsIdleOnTheNinthOfAv
