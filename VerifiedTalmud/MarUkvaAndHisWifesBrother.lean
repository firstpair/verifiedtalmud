import VerifiedTalmud.Catalog
/-! 20b:12. The deceased was his wife’s brother. Rav Huna’s ground of honoring one’s wife does not extend to this case. Among these three relatives of the wife, both parents qualify and the brother alone falls outside the rule. -/
namespace Talmud.MarUkvaAndHisWifesBrother
open Catalog

def words : List String := ["מר", "עוקבא", "שכיב", "ליה", "בר", "חמוה", "סבר", "למיתב", "עליה", "שבעה", "ושלשים", "על", "רב", "הונא", "לגביה", "אשכחיה", "אמר", "ליה", "צודנייתא", "בעית", "למיכל", "לא", "אמרו", "לכבוד", "אשתו", "אלא", "חמיו", "וחמותו"]

inductive Kin where | father | mother | brother deriving DecidableEq
abbrev honor (k : Kin) := k = .father ∨ k = .mother

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva» then decide ((words.drop 0).take 2 = ["מר", "עוקבא"]) else
  if p = «rav-huna» then decide ((words.drop 12).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «mar-ukva» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 6 = ["מר", "עוקבא", "שכיב", "ליה", "בר", "חמוה"] ∧
     (words.drop 21).take 7 = ["לא", "אמרו", "לכבוד", "אשתו", "אלא", "חמיו", "וחמותו"]) ∧
    (¬ honor .brother) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Kin) :
    (inPassage «mar-ukva» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 21).take 7 = ["לא", "אמרו", "לכבוד", "אשתו", "אלא", "חמיו", "וחמותו"]) ∧
    (honor k ↔ k ≠ .brother) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.MarUkvaAndHisWifesBrother
