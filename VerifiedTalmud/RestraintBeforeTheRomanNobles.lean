import VerifiedTalmud.Catalog
/-! 31a:13. Record the mother’s actions in Rav Dimi’s narrative order. Use absence of shaming as the constraint on the account. Test adding that response to the three actions. -/
namespace Talmud.RestraintBeforeTheRomanNobles
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "אמר", "פעם", "אחת", "היה", "לבוש", "סירקון", "של", "זהב", "והיה", "יושב", "בין", "גדולי", "רומי", "ובאתה", "אמו", "וקרעתו", "ממנו", "וטפחה", "לו", "על", "ראשו", "וירקה", "לו", "בפניו", "ולא", "הכלימה"]

inductive Event where | tore | struck | spat | shamedMother deriving DecidableEq
abbrev reported := [Event.tore,.struck,.spat]

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 2).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     (words.drop 0).take 5 = ["כי", "אתא", "רב", "דימי", "אמר"] ∧
     (words.drop 19).take 9 = ["וקרעתו", "ממנו", "וטפחה", "לו", "על", "ראשו", "וירקה", "לו", "בפניו"]) ∧
    (reported.head? = some .tore ∧ reported[1]? = some .struck ∧ reported.getLast? = some .spat) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     (words.drop 25).take 5 = ["וירקה", "לו", "בפניו", "ולא", "הכלימה"]) ∧
    (Event.shamedMother ∉ reported ∧ Event.shamedMother ∈ reported ++ [.shamedMother]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RestraintBeforeTheRomanNobles
