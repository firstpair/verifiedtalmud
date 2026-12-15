import VerifiedTalmud.Catalog
/-! 22a:17. In any case it poses a difficulty for Rav Asi (rav-assi, the Babylonian Rav Asi). The flag marks an answer. The mishna speaks of a gentile creditor who accepted Jewish law and so takes inferior land. The flags mark a gentile and acceptance. -/
namespace Talmud.GentileCreditorAcceptingJewishLaw
open Catalog

def words : List String := ["מ\"מ", "לרב", "אסי", "קשיא", "לעולם", "בבעל", "חוב", "עובד", "כוכבים", "שקיבל", "עליו", "לדון", "בדיני", "ישראל", "א\"ה", "רבית", "נמי", "לא", "נישקול", "שקיבל", "לזו", "ולא", "קיבל", "עליו", "לזו"]

abbrev fromInferiorLand (gentile acceptedJewishLaw : Bool) : Bool := !gentile || acceptedJewishLaw
abbrev difficulty (p : Person) (answered : Bool) : Bool := decide (p = «rav-assi») && !answered

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 1).take 2 = ["לרב", "אסי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 0).take 4 = ["מ\"מ", "לרב", "אסי", "קשיא"]) ∧
    (difficulty «rav-assi» a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 4).take 10 = ["לעולם", "בבעל", "חוב", "עובד", "כוכבים", "שקיבל", "עליו", "לדון", "בדיני", "ישראל"]) ∧
    (fromInferiorLand true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GentileCreditorAcceptingJewishLaw
